import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op (op x1 x2) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op (op x1 x2) (op x0 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op (op x0 x2) (op x1 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c910 (op (op c910 c900) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 (op (op c910 c900) (op c900 c910)))))) s2_4) : (op c910 (op (op c900 c910) (op c910 (op (op c910 c900) (op c900 c910))))) = (op c910 (op (op c901 c910) (op c910 (op (op c910 c900) (op c900 c910))))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c901 c910) (op c910 (op (op c910 c900) h))))) s2_4) : (op c910 (op (op c901 c910) (op c910 (op (op c910 c900) (op c900 c910))))) = (op c910 (op (op c901 c910) (op c910 (op (op c910 c900) (op c901 c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 c910) (op c910 (op (op c910 c900) (op c901 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op (op x0 x2) (op x1 x0))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2))
  have e36 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x2 x0)) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x2 x0))) (e25 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (op x2 x0)) = (i1 (op (op x0 x1) (op x2 x0)) (op x2 x0))).trans ((e10 (op x0 x1) (op x2 x0)) : (i1 (op (op x0 x1) (op x2 x0)) (op x2 x0)) = (op x0 x1)))
  have e165 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (d1 x0 x2 x1)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (e25 x0 x2 x1).symm) : (op x0 (op (op x1 x0) (op x0 (d1 x0 x2 x1)))) = (op x0 (op (op x1 x0) (op x0 (op (op x0 x2) (op x1 x0)))))).trans ((e8 x0 x1 x2) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x2) (op x1 x0))))) = x1))
  have e166 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op x0 (d1 x0 x2 (op x0 x3)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op x0 (d1 x0 x2 h))), (e165 x0 h x2)⟩) (op (op (op x0 x3) x0) (op x0 (d1 x0 x2 (op x0 x3)))) x3 (e165 x0 (op x0 x3) x2)
  obtain ⟨d2, e167⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op x1 (d1 x1 x0 x0))) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 (d1 x1 x0 x0))), fun x0 x1 => rfl⟩
  have e168 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 (d1 x1 x0 x0))) = (d2 x0 x1) := fun x0 x1 => ((e167 x0 x1).symm : (op (op x0 x1) (op x1 (d1 x1 x0 x0))) = (d2 x0 x1))
  have e170 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e167 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op x0 x1) x0) (op x0 (d1 x0 (op x0 x1) (op x0 x1))))).trans ((e166 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (op x0 (d1 x0 (op x0 x1) (op x0 x1)))) = x1))
  have e173 : ∀ (x0 x1 x2 : M), (i1 x0 (op (op x0 x1) (op x1 (d1 x1 x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (op x0 x1) (op x1 (d1 x1 x2 x0))))) (e165 x1 x0 x2).symm) : (i1 x0 (op (op x0 x1) (op x1 (d1 x1 x2 x0)))) = (i1 (op x1 (op (op x0 x1) (op x1 (d1 x1 x2 x0)))) (op (op x0 x1) (op x1 (d1 x1 x2 x0))))).trans ((e10 x1 (op (op x0 x1) (op x1 (d1 x1 x2 x0)))) : (i1 (op x1 (op (op x0 x1) (op x1 (d1 x1 x2 x0)))) (op (op x0 x1) (op x1 (d1 x1 x2 x0)))) = x1))
  have e220 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x1))) (e9 x0 x1).symm) : (d2 x0 (i1 x0 x1)) = (d2 (op (i1 x0 x1) x1) (i1 x0 x1))).trans ((e170 (i1 x0 x1) x1) : (d2 (op (i1 x0 x1) x1) (i1 x0 x1)) = x1))
  have e331 : ∀ (x0 x2 x3 : M), (op (op x0 (i1 x0 x3)) (op (i1 x0 x3) (d1 (i1 x0 x3) x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (op x0 h) (op h (d1 h x2 x0))), (e173 x0 h x2)⟩) (op (op x0 (i1 x0 x3)) (op (i1 x0 x3) (d1 (i1 x0 x3) x2 x0))) x3 (e173 x0 (i1 x0 x3) x2)
  obtain ⟨d3, e332⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x0) (op x0 (d1 x0 x0 x1))) := ⟨fun x0 x1 => (op (op x1 x0) (op x0 (d1 x0 x0 x1))), fun x0 x1 => rfl⟩
  have e333 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 (d1 x1 x1 x0))) = (d3 x1 x0) := fun x0 x1 => ((e332 x1 x0).symm : (op (op x0 x1) (op x1 (d1 x1 x1 x0))) = (d3 x1 x0))
  have e334 : ∀ (x0 x1 : M), (i1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e332 x1 x0)) : (i1 x0 (d3 x1 x0)) = (i1 x0 (op (op x0 x1) (op x1 (d1 x1 x1 x0))))).trans ((e173 x0 x1 x1) : (i1 x0 (op (op x0 x1) (op x1 (d1 x1 x1 x0)))) = x1))
  have e335 : ∀ (x0 x1 : M), (d3 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e332 (i1 x0 x1) x0) : (d3 (i1 x0 x1) x0) = (op (op x0 (i1 x0 x1)) (op (i1 x0 x1) (d1 (i1 x0 x1) (i1 x0 x1) x0)))).trans ((e331 x0 (i1 x0 x1) x1) : (op (op x0 (i1 x0 x1)) (op (i1 x0 x1) (d1 (i1 x0 x1) (i1 x0 x1) x0))) = x1))
  have e352 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e334 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (i1 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e9 x1 (d3 x0 x1)) : (op (i1 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e360 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e334 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (i1 x0 (d3 x1 x0)))).trans ((e220 x0 (d3 x1 x0)) : (d2 x0 (i1 x0 (d3 x1 x0))) = (d3 x1 x0)))
  have e366 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e10 x0 x1).symm) : (d3 x0 (op x0 x1)) = (d3 (i1 (op x0 x1) x1) (op x0 x1))).trans ((e335 (op x0 x1) x1) : (d3 (i1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e382 : ∀ (x0 x1 : M), (d3 (op x0 x1) (d3 x1 x0)) = (op x1 (d1 x1 x0 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 (op x0 x1) h)) (e360 x0 x1).symm) : (d3 (op x0 x1) (d3 x1 x0)) = (d3 (op x0 x1) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 (op x0 x1) h)) (e168 x0 x1).symm) : (d3 (op x0 x1) (d2 x0 x1)) = (d3 (op x0 x1) (op (op x0 x1) (op x1 (d1 x1 x0 x0)))))).trans ((e366 (op x0 x1) (op x1 (d1 x1 x0 x0))) : (d3 (op x0 x1) (op (op x0 x1) (op x1 (d1 x1 x0 x0)))) = (op x1 (d1 x1 x0 x0))))
  have e385 : ∀ (x0 x1 : M), (i1 (d3 x0 x1) (op x0 (d1 x0 x0 x1))) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x0 (d1 x0 x0 x1)))) (e333 x1 x0).symm) : (i1 (d3 x0 x1) (op x0 (d1 x0 x0 x1))) = (i1 (op (op x1 x0) (op x0 (d1 x0 x0 x1))) (op x0 (d1 x0 x0 x1)))).trans ((e10 (op x1 x0) (op x0 (d1 x0 x0 x1))) : (i1 (op (op x1 x0) (op x0 (d1 x0 x0 x1))) (op x0 (d1 x0 x0 x1))) = (op x1 x0)))
  have e562 : ∀ (x0 x1 : M), (op x0 (d1 x0 x0 x1)) = (op x0 (d1 x0 x1 x1)) := fun x0 x1 => ((((e335 (d3 x0 x1) (op x0 (d1 x0 x0 x1))).symm : (op x0 (d1 x0 x0 x1)) = (d3 (i1 (d3 x0 x1) (op x0 (d1 x0 x0 x1))) (d3 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d3 x0 x1))) (e385 x0 x1)) : (d3 (i1 (d3 x0 x1) (op x0 (d1 x0 x0 x1))) (d3 x0 x1)) = (d3 (op x1 x0) (d3 x0 x1)))).trans ((e382 x1 x0) : (d3 (op x1 x0) (d3 x0 x1)) = (op x0 (d1 x0 x1 x1))))
  have e583 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d1 x0 x1 x1) := fun x0 x1 => ((((e366 x0 (d1 x0 x0 x1)).symm : (d1 x0 x0 x1) = (d3 x0 (op x0 (d1 x0 x0 x1)))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e562 x0 x1)) : (d3 x0 (op x0 (d1 x0 x0 x1))) = (d3 x0 (op x0 (d1 x0 x1 x1))))).trans ((e366 x0 (d1 x0 x1 x1)) : (d3 x0 (op x0 (d1 x0 x1 x1))) = (d1 x0 x1 x1)))
  have e607 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e36 x0 x0 x1).symm : (op x0 x0) = (i1 (d1 x0 x0 x1) (op x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (op x1 x0))) (e583 x0 x1)) : (i1 (d1 x0 x0 x1) (op x1 x0)) = (i1 (d1 x0 x1 x1) (op x1 x0)))).trans ((e36 x0 x1 x1) : (i1 (d1 x0 x1 x1) (op x1 x0)) = (op x0 x1)))
  have e636 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e607 x0 (d3 x0 x1)) : (op x0 x0) = (op x0 (d3 x0 x1))).trans ((e352 x0 x1) : (op x0 (d3 x0 x1)) = x1))
  intro ua ub
  exact (e636 ua ua).symm.trans (e636 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op (op x1 x2) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

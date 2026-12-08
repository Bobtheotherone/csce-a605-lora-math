import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) (op x1 (op x1 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) (op x1 (op x1 x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 (op x0 x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 (op x0 x0))) = x2)
    have s2_4 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 c911) c900) c910) c910) (op c910 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op (op (op h c910) c910) (op c910 (op c910 c910)))) s2_4) : (op (op (op (op (op c910 c911) c900) c910) c910) (op c910 (op c910 c910))) = (op (op (op (op (op c910 c911) c901) c910) c910) (op c910 (op c910 c910))))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 c911) c901) c910) c910) (op c910 (op c910 c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 (op x0 x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 (op x0 x0))) = x2)
  have e5 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op x0 x1) (i1 x2 x0 x1)) = x2)
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i1 x1 (op x2 x3) (i1 x0 x2 x3)))) (e5 x2 x3 x0).symm) : (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3)))).trans ((e5 (op x2 x3) (i1 x0 x2 x3) x1) : (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i1 x0 (op x0 x0) (i1 x1 x0 x0)) := ⟨fun x0 x1 => (i1 x0 (op x0 x0) (i1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e12 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (i1 x1 (op x1 x1) (i1 x0 x1 x1)))).trans ((e8 x0 x1 x1 x1) : (op x0 (i1 x1 (op x1 x1) (i1 x0 x1 x1))) = x1))
  have e41 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) (op x3 (op x0 (op x0 x0)))) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 (op x0 x0)))) (fun (h : M) => ⟨(op (op (op (op x0 x1) h) x0) x0), (e4 x0 x1 h)⟩) (op (op (op (op x0 x1) (op x3 (op x0 (op x0 x0)))) x0) x0) x3 (e4 x0 x1 (op x3 (op x0 (op x0 x0))))
  have e46 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 (op x0 (op x0 x0)))) x0) x0) = x2 := fun x0 x1 x2 => ((e41 x0 x1 x2) : (op (op (op (op x0 x1) (op x2 (op x0 (op x0 x0)))) x0) x0) = x2)
  obtain ⟨d3, e67⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op x1 (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x1))), fun x0 x1 => rfl⟩
  have e68 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x1))) = (d3 x0 x1) := fun x0 x1 => ((e67 x0 x1).symm : (op x0 (op x1 (op x1 x1))) = (d3 x0 x1))
  have e147 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (d3 x2 x0)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) x0) x0)) (e68 x2 x0).symm) : (op (op (op (op x0 x1) (d3 x2 x0)) x0) x0) = (op (op (op (op x0 x1) (op x2 (op x0 (op x0 x0)))) x0) x0)).trans ((e46 x0 x1 x2) : (op (op (op (op x0 x1) (op x2 (op x0 (op x0 x0)))) x0) x0) = x2))
  obtain ⟨d4, e151⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 x0) (d3 x0 x1)) := ⟨fun x0 x1 => (op (op x1 x0) (d3 x0 x1)), fun x0 x1 => rfl⟩
  have e153 : ∀ (x0 x1 : M), (op (op (d4 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e151 x0 x1)) : (op (op (d4 x0 x1) x1) x1) = (op (op (op (op x1 x0) (d3 x0 x1)) x1) x1)).trans ((e147 x1 x0 x0) : (op (op (op (op x1 x0) (d3 x0 x1)) x1) x1) = x0))
  have e162 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d3 x1 x2)) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (d3 x1 x2)) x2) x2)) (e14 x2 x0).symm) : (op (op (op x0 (d3 x1 x2)) x2) x2) = (op (op (op (op x2 (d1 x0 x2)) (d3 x1 x2)) x2) x2)).trans ((e147 x2 (d1 x0 x2) x1) : (op (op (op (op x2 (d1 x0 x2)) (d3 x1 x2)) x2) x2) = x1))
  have e382 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e153 x0 (d3 x2 x1)).symm) : (op (op x0 x1) x1) = (op (op (op (op (d4 x0 (d3 x2 x1)) (d3 x2 x1)) (d3 x2 x1)) x1) x1)).trans ((e162 (op (d4 x0 (d3 x2 x1)) (d3 x2 x1)) x2 x1) : (op (op (op (op (d4 x0 (d3 x2 x1)) (d3 x2 x1)) (d3 x2 x1)) x1) x1) = x2))
  intro ua ub
  exact (e382 ua ua ua).symm.trans (e382 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) (op x1 (op x1 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

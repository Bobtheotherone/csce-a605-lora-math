import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x2 x1)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x2 x1)) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) (op c900 c910)) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op h (op c900 c910)) (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) (op c900 c910)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op c900 c910)) (op c910 c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) (op c900 c910)) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c901) (op c900 c910)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op c900 c910)) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op (op c910 c901) (op c900 c910)) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x1)) x0) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2))
  have e24 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x1)) = (op x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x1))) (e15 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (op x0 x1)) = (i1 (op (op x0 x1) (op x2 x0)) (op x0 x1))).trans ((e8 (op x0 x1) (op x2 x0)) : (i1 (op (op x0 x1) (op x2 x0)) (op x0 x1)) = (op x2 x0)))
  have e58 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x0 x1)) x0) x0)) (e15 x0 x1 x2).symm) : (op (op (op (d1 x0 x1 x2) (op x0 x1)) x0) x0) = (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x1)) x0) x0)).trans ((e6 x0 x1 x2) : (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x1)) x0) x0) = x1))
  have e59 : ∀ (x0 x2 x3 : M), (op (op (d1 x0 (op x3 x0) x2) (op x0 (op x3 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (d1 x0 h x2) (op x0 h)) x0), (e58 x0 h x2)⟩) (op (op (d1 x0 (op x3 x0) x2) (op x0 (op x3 x0))) x0) x3 (e58 x0 (op x3 x0) x2)
  obtain ⟨d2, e60⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x1 x0 x0) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (d1 x1 x0 x0) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e62 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e60 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x1 x0 x0) (op x1 x0)) x1) x1)).trans ((e58 x1 x0 x0) : (op (op (op (d1 x1 x0 x0) (op x1 x0)) x1) x1) = x0))
  have e63 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e60 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 x1 (op x0 x1) (op x0 x1)) (op x1 (op x0 x1))) x1)).trans ((e59 x1 (op x0 x1) x0) : (op (op (d1 x1 (op x0 x1) (op x0 x1)) (op x1 (op x0 x1))) x1) = x0))
  have e65 : ∀ (x0 x2 x3 : M), (op (d1 x0 (op (op x3 x0) x0) x2) (op x0 (op (op x3 x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (d1 x0 h x2) (op x0 h)), (e58 x0 h x2)⟩) (op (d1 x0 (op (op x3 x0) x0) x2) (op x0 (op (op x3 x0) x0))) x3 (e58 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e66⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x1 x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x1 x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e67 : ∀ (x0 x1 : M), (op (d1 x0 x1 x1) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e66 x1 x0).symm : (op (d1 x0 x1 x1) (op x0 x1)) = (d3 x1 x0))
  have e69 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e66 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (d1 x1 (op (op x0 x1) x1) (op (op x0 x1) x1)) (op x1 (op (op x0 x1) x1)))).trans ((e65 x1 (op (op x0 x1) x1) x0) : (op (d1 x1 (op (op x0 x1) x1) (op (op x0 x1) x1)) (op x1 (op (op x0 x1) x1))) = x0))
  have e95 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x1))) (e7 x1 x0).symm) : (d2 x0 (i1 x0 x1)) = (d2 (op x1 (i1 x0 x1)) (i1 x0 x1))).trans ((e63 x1 (i1 x0 x1)) : (d2 (op x1 (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e119 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 x2 => (((e69 (op (d1 x0 x1 x2) (op x0 x1)) x0).symm : (op (d1 x0 x1 x2) (op x0 x1)) = (d3 (op (op (op (d1 x0 x1 x2) (op x0 x1)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e58 x0 x1 x2)) : (d3 (op (op (op (d1 x0 x1 x2) (op x0 x1)) x0) x0) x0) = (d3 x1 x0)))
  have e152 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) (op x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e67 x1 x0).symm) : (d2 (d3 x0 x1) (op x1 x0)) = (d2 (op (d1 x1 x0 x0) (op x1 x0)) (op x1 x0))).trans ((e63 (d1 x1 x0 x0) (op x1 x0)) : (d2 (op (d1 x1 x0 x0) (op x1 x0)) (op x1 x0)) = (d1 x1 x0 x0)))
  have e298 : ∀ (x0 x1 x2 : M), (i1 (d3 x0 x1) (d1 x1 x0 x2)) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 x1 x0 x2))) (e119 x1 x0 x2).symm) : (i1 (d3 x0 x1) (d1 x1 x0 x2)) = (i1 (op (d1 x1 x0 x2) (op x1 x0)) (d1 x1 x0 x2))).trans ((e8 (d1 x1 x0 x2) (op x1 x0)) : (i1 (op (d1 x1 x0 x2) (op x1 x0)) (d1 x1 x0 x2)) = (op x1 x0)))
  have e374 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e152 x1 x0).symm : (d1 x0 x1 x1) = (d2 (d3 x1 x0) (op x0 x1))).trans ((congrArg (fun (h : M) => (d2 (d3 x1 x0) h)) (e298 x1 x0 x2).symm) : (d2 (d3 x1 x0) (op x0 x1)) = (d2 (d3 x1 x0) (i1 (d3 x1 x0) (d1 x0 x1 x2))))).trans ((e95 (d3 x1 x0) (d1 x0 x1 x2)) : (d2 (d3 x1 x0) (i1 (d3 x1 x0) (d1 x0 x1 x2))) = (d1 x0 x1 x2)))
  have e388 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e24 x1 x2 x0).symm : (op x0 x1) = (i1 (d1 x1 x2 x0) (op x1 x2))).trans ((congrArg (fun (h : M) => (i1 h (op x1 x2))) (e374 x1 x2 x0).symm) : (i1 (d1 x1 x2 x0) (op x1 x2)) = (i1 (d1 x1 x2 x2) (op x1 x2)))).trans ((e24 x1 x2 x2) : (i1 (d1 x1 x2 x2) (op x1 x2)) = (op x2 x1)))
  have e413 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e388 (d2 x2 x1) x1 x0).symm : (op x0 x1) = (op (d2 x2 x1) x1)).trans ((e62 x2 x1) : (op (d2 x2 x1) x1) = x2))
  intro ua ub
  exact (e413 ua ua ua).symm.trans (e413 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x2 x1)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

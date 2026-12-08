import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 x1) (op (op x1 x1) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 x1) (op (op x1 x1) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c900 c910) (op (op c910 c910) c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) (op (op c910 c910) c910))))) s2_4) : (op c910 (op (op c900 c910) (op (op c900 c910) (op (op c910 c910) c910)))) = (op c910 (op (op c901 c910) (op (op c900 c910) (op (op c910 c910) c910)))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op c900 c910) (op (op c910 c910) c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op (op x0 x0) x0))))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0)))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op (op x0 x0) x0))))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op (op x0 x0) x0)))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 (op (op x0 x0) x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op (op x0 x0) x0)) (op (op x0 x0) x0))))).trans ((s4_11 x0 x1 (i1 x2 (op (op x0 x0) x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op (op x0 x0) x0)) (op (op x0 x0) x0)))) = x1))
    have s4_22 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_16 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_16 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_22 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_22 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j8 : ∀ (c910 c900 c901 : M), (op (op c910 c900) (op (op c900 c900) c900)) = (op (op c910 c901) (op (op c901 c901) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_24 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op (op x0 x0) x0))))) (s8_10 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0)))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op (op x0 x0) x0))))).trans ((s8_9 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op (op x0 x0) x0)))) = x1))
    have s8_33 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s8_10 x2 (op (op x0 x0) x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op (op x0 x0) x0)) (op (op x0 x0) x0))))).trans ((s8_24 x0 x1 (i1 x2 (op (op x0 x0) x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op (op x0 x0) x0)) (op (op x0 x0) x0)))) = x1))
    have s8_41 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s8_12 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s8_33 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s8_41 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s8_41 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i4 x2 x1)) (op (op (i4 x2 x1) (i4 x2 x1)) (i4 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x0 x0) x0))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x0 x0) x0))) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op (op x1 x0) (op (op x0 x0) x0)) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op (op x1 x0) (op (op x0 x0) x0)) x1) x0 (e8 x1 (op (op x1 x0) (op (op x0 x0) x0)))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e22 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) (op (op x1 x1) x1)) x0) = x1 := fun x0 x1 => ((e9 x1 x0) : (i4 (op (op x0 x1) (op (op x1 x1) x1)) x0) = x1)
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e37 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e36 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e48 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) (d1 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 (op (op x0 x1) h) x0)) (e37 x1).symm) : (i4 (op (op x0 x1) (d1 x1)) x0) = (i4 (op (op x0 x1) (op (op x1 x1) x1)) x0)).trans ((e22 x0 x1) : (i4 (op (op x0 x1) (op (op x1 x1) x1)) x0) = x1))
  obtain ⟨d2, e50⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x0) (d1 x0)) := ⟨fun x0 x1 => (op (op x1 x0) (d1 x0)), fun x0 x1 => rfl⟩
  have e51 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x1)) = (d2 x1 x0) := fun x0 x1 => ((e50 x1 x0).symm : (op (op x0 x1) (d1 x1)) = (d2 x1 x0))
  have e52 : ∀ (x0 x1 : M), (i4 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1)) (e50 x0 x1)) : (i4 (d2 x0 x1) x1) = (i4 (op (op x1 x0) (d1 x0)) x1)).trans ((e48 x1 x0) : (i4 (op (op x1 x0) (d1 x0)) x1) = x0))
  have e55 : ∀ (x0 x1 : M), (i4 (op x0 (d1 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 (op h (d1 x1)) (i1 x0 x1))) (e15 x0 x1).symm) : (i4 (op x0 (d1 x1)) (i1 x0 x1)) = (i4 (op (op (i1 x0 x1) x1) (d1 x1)) (i1 x0 x1))).trans ((e48 (i1 x0 x1) x1) : (i4 (op (op (i1 x0 x1) x1) (d1 x1)) (i1 x0 x1)) = x1))
  have e70 : ∀ (x0 x1 : M), (i4 x0 (i1 (i1 x0 (d1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h (i1 (i1 x0 (d1 x1)) x1))) (e15 x0 (d1 x1)).symm) : (i4 x0 (i1 (i1 x0 (d1 x1)) x1)) = (i4 (op (i1 x0 (d1 x1)) (d1 x1)) (i1 (i1 x0 (d1 x1)) x1))).trans ((e55 (i1 x0 (d1 x1)) x1) : (i4 (op (i1 x0 (d1 x1)) (d1 x1)) (i1 (i1 x0 (d1 x1)) x1)) = x1))
  have e141 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d2 x0 x2))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e51 x2 x0).symm) : (op x0 (op (op x1 x0) (d2 x0 x2))) = (op x0 (op (op x1 x0) (op (op x2 x0) (d1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x2 x0) h)))) (e37 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) (d1 x0)))) = (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))))).trans ((e14 x0 x1 x2) : (op x0 (op (op x1 x0) (op (op x2 x0) (op (op x0 x0) x0)))) = x1))
  have e142 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (d2 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (d2 x0 x2)), (e141 x0 h x2)⟩) (op (op (op x0 x3) x0) (d2 x0 x2)) x3 (e141 x0 (op x0 x3) x2)
  obtain ⟨d3, e143⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (d2 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e146 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e143 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (op (op (op x0 x1) x0) (d2 x0 (op x0 x1)))).trans ((e142 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (d2 x0 (op x0 x1))) = x1))
  have e147 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (d2 x0 x2)) = x1 := fun x0 x1 x2 => ((e142 x0 x2 x1) : (op (op (op x0 x1) x0) (d2 x0 x2)) = x1)
  have e230 : ∀ (x0 x1 : M), (op (d1 x0) (d2 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e37 x0).symm) : (op (d1 x0) (d2 x0 x1)) = (op (op (op x0 x0) x0) (d2 x0 x1))).trans ((e147 x0 x0 x1) : (op (op (op x0 x0) x0) (d2 x0 x1)) = x0))
  have e298 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 x0 (d1 x0)) := fun x0 x1 => (((e146 (d1 x0) (d2 x0 x1)).symm : (d2 x0 x1) = (d3 (op (d1 x0) (d2 x0 x1)) (d1 x0))).trans ((congrArg (fun (h : M) => (d3 h (d1 x0))) (e230 x0 x1)) : (d3 (op (d1 x0) (d2 x0 x1)) (d1 x0)) = (d3 x0 (d1 x0))))
  have e308 : ∀ (x0 x1 : M), (i4 (d3 x0 (d1 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1)) (e298 x0 x1).symm) : (i4 (d3 x0 (d1 x0)) x1) = (i4 (d2 x0 x1) x1)).trans ((e52 x0 x1) : (i4 (d2 x0 x1) x1) = x0))
  have e329 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e70 (d3 x1 (d1 x1)) x0).symm : x0 = (i4 (d3 x1 (d1 x1)) (i1 (i1 (d3 x1 (d1 x1)) (d1 x0)) x0))).trans ((e308 x1 (i1 (i1 (d3 x1 (d1 x1)) (d1 x0)) x0)) : (i4 (d3 x1 (d1 x1)) (i1 (i1 (d3 x1 (d1 x1)) (d1 x0)) x0)) = x1))
  intro ua ub
  exact (e329 ua ua).symm.trans (e329 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 x1) (op (op x1 x1) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

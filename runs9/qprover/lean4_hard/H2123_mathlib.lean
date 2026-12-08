import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 (op x3 x1)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 (op x3 x1)))) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) x3)) x0) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (s2_3 (op x0 x0) x0 x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0))))) x1)) (op x0 x0)))) x2)) x0)).trans ((s2_3 x0 (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0))))) x1)) x0 x2) : (op (op x0 (op (op x0 (op x0 (op (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0))))) x1)) (op x0 x0)))) x2)) x0) = x2))
    have s2_8 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) h) x3)) (op x0 (op (op x0 (op x0 x1)) x2)))) (s2_6 x0 x1 x2).symm) : (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op x0 (op (op x0 (op x0 x1)) x2)) x0)) x3)) (op x0 (op (op x0 (op x0 x1)) x2)))).trans ((s2_6 (op x0 (op (op x0 (op x0 x1)) x2)) x0 x3) : (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op x0 (op (op x0 (op x0 x1)) x2)) x0)) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = x3))
    have s2_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op x0 x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op h x2)) (op x0 (op (op x0 (op x0 x1)) x0)))) (s2_6 x0 x1 x0).symm) : (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op x0 x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x2)) (op x0 (op (op x0 (op x0 x1)) x0)))).trans ((s2_8 x0 x1 x0 x2) : (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = x2))
    have s2_10 : c900 = c901 := ((((s2_9 c910 c900 c900).symm : c900 = (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c900)) (op c910 (op (op c910 (op c910 c900)) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c910 (op c910 c900)) c910)) h) (op c910 (op (op c910 (op c910 c900)) c910)))) s2_4) : (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c900)) (op c910 (op (op c910 (op c910 c900)) c910))) = (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c901)) (op c910 (op (op c910 (op c910 c900)) c910))))).trans ((s2_9 c910 c900 c901) : (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c901)) (op c910 (op (op c910 (op c910 c900)) c910))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 c910)) = (op c901 (op c911 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) x3)) x0) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (s4_5 (op x0 x0) x0 x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0))))) x1)) (op x0 x0)))) x2)) x0)).trans ((s4_5 x0 (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0))))) x1)) x0 x2) : (op (op x0 (op (op x0 (op x0 (op (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0))))) x1)) (op x0 x0)))) x2)) x0) = x2))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x0)) (s4_6 x0 x1).symm) : (op (op x0 (op (op x0 x1) x2)) x0) = (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0)).trans ((s4_13 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0) = x2))
    have s4_21 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (s4_6 x0 x1).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op x0 (i1 x1 x0)) x2)) x0)).trans ((s4_16 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (i1 x1 x0)) x2)) x0) = x2))
    have s4_24 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (s4_16 x0 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0)).trans ((s4_16 x0 (op (op x0 x0) x1) x0) : (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0) = x0))
    have s4_26 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s4_6 x1 x0).symm) : (op x0 x1) = (op (op x1 (i1 x0 x1)) x1)).trans ((s4_24 x1 (i1 x0 x1)) : (op (op x1 (i1 x0 x1)) x1) = x1))
    have s4_31 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((s4_26 x1 x0).symm : x0 = (op x1 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (s4_26 x0 x1).symm) : (op x1 x0) = (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (s4_26 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op x0 x1)) x0))).trans ((s4_21 x0 x0 x1) : (op (op x0 (op x0 x1)) x0) = x1))
    exact (((s4_31 c900 c900).symm : c900 = c900).trans ((s4_31 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i2 x3 x1 x2) (op x2 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 x1))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 x1))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) x3)) x0) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) (op x2 x1)) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (i2 x0 x1 x2) (op x2 x1)) = x0)
  have e14 : ∀ (x0 x1 x2 : M), (op (i2 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 (i1 x1 x2) x2) h)) (e7 x2 x1).symm) : (op (i2 x0 (i1 x1 x2) x2) x1) = (op (i2 x0 (i1 x1 x2) x2) (op x2 (i1 x1 x2)))).trans ((e9 x0 (i1 x1 x2) x2) : (op (i2 x0 (i1 x1 x2) x2) (op x2 (i1 x1 x2))) = x0))
  have e20 : ∀ (x1 x2 x3 : M), (i2 (op x3 x1) (i1 x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(i2 h (i1 x1 x2) x2), (e14 h x1 x2)⟩) (i2 (op x3 x1) (i1 x1 x2) x2) x3 (e14 (op x3 x1) x1 x2)
  obtain ⟨d1, e21⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i2 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i2 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e21 x0 x1)) : (op (d1 x0 x1) x1) = (op (i2 x0 (i1 x1 x0) x0) x1)).trans ((e14 x0 x1 x0) : (op (i2 x0 (i1 x1 x0) x0) x1) = x0))
  have e24 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e21 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (i2 (op x0 x1) (i1 x1 (op x0 x1)) (op x0 x1))).trans ((e20 x1 (op x0 x1) x0) : (i2 (op x0 x1) (i1 x1 (op x0 x1)) (op x0 x1)) = x0))
  have e67 : ∀ (x0 x1 x2 x4 : M), (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) (op x4 x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) h)), (e6 x0 x1 x2 h)⟩) (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) (op x4 x0))) x4 (e6 x0 x1 x2 (op x4 x0))
  have e68 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e67 x0 x1 x2 x3) : (op x0 (op (op x0 (op x0 (op x1 (op x2 x0)))) (op x3 x0))) = x3)
  obtain ⟨d2, e70⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 (op x0 (op x0 x1)))) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 (op x0 x1)))) x0), fun x0 x1 => rfl⟩
  have e72 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e70 x1 x0)) : (op (op x0 (d2 x1 x0)) x0) = (op (op x0 (op (op x0 (op x0 (op x1 (op x1 x0)))) x1)) x0)).trans ((e6 x0 x1 x1 x1) : (op (op x0 (op (op x0 (op x0 (op x1 (op x1 x0)))) x1)) x0) = x1))
  have e94 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e24 (op x0 (d2 x1 x0)) x0).symm : (op x0 (d2 x1 x0)) = (d1 (op (op x0 (d2 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e72 x0 x1)) : (d1 (op (op x0 (d2 x1 x0)) x0) x0) = (d1 x1 x0)))
  have e185 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x0)) (e68 x0 x0 x0 x1).symm) : (op (op x0 (op (op x0 x1) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op x0 (op x0 (op x0 (op x0 x0)))) (op x1 x0)))) x2)) x0)).trans ((e6 x0 (op x0 (op x0 (op x0 (op x0 x0)))) x1 x2) : (op (op x0 (op (op x0 (op x0 (op (op x0 (op x0 (op x0 (op x0 x0)))) (op x1 x0)))) x2)) x0) = x2))
  have e217 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e185 x0 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0)).trans ((e185 x0 (op (op x0 x0) x1) x0) : (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0) = x0))
  have e260 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e23 x0 x1).symm : x0 = (op (d1 x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e94 x1 x0).symm) : (op (d1 x0 x1) x1) = (op (op x1 (d2 x0 x1)) x1))).trans ((e217 x1 (d2 x0 x1)) : (op (op x1 (d2 x0 x1)) x1) = x1))
  intro ua ub
  exact (e260 ua ua).symm.trans (e260 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 (op x3 x1)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

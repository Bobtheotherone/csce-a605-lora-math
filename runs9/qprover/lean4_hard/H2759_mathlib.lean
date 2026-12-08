import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 (op x1 (op (op x2 x3) x1))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 (op x1 (op (op x2 x3) x1))) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 (op x0 (op (op x1 x2) x0))) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op x0 (op x0 (op (op x1 x2) x0))) x3)) x0) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (s2_3 x0 x0 x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1)) x0))) x2)) x0)).trans ((s2_3 x0 x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1) x2) : (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1)) x0))) x2)) x0) = x2))
    have s2_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) h) x3)) (op x0 (op (op x0 (op x0 x1)) x2)))) (s2_5 x0 x1 x2).symm) : (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op x0 (op (op x0 (op x0 x1)) x2)) x0)) x3)) (op x0 (op (op x0 (op x0 x1)) x2)))).trans ((s2_5 (op x0 (op (op x0 (op x0 x1)) x2)) x0 x3) : (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op x0 (op (op x0 (op x0 x1)) x2)) x0)) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = x3))
    have s2_8 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op x0 x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op h x2)) (op x0 (op (op x0 (op x0 x1)) x0)))) (s2_5 x0 x1 x0).symm) : (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op x0 x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x2)) (op x0 (op (op x0 (op x0 x1)) x0)))).trans ((s2_7 x0 x1 x0 x2) : (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = x2))
    have s2_9 : c900 = c901 := ((((s2_8 c910 c900 c900).symm : c900 = (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c900)) (op c910 (op (op c910 (op c910 c900)) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c910 (op c910 c900)) c910)) h) (op c910 (op (op c910 (op c910 c900)) c910)))) s2_4) : (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c900)) (op c910 (op (op c910 (op c910 c900)) c910))) = (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c901)) (op c910 (op (op c910 (op c910 c900)) c910))))).trans ((s2_8 c910 c900 c901) : (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c901)) (op c910 (op (op c910 (op c910 c900)) c910))) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) c910) = (op (op c901 c911) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 (op x0 (op (op x1 x2) x0))) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op x0 (op x0 (op (op x1 x2) x0))) x3)) x0) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_14 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (s4_5 x0 x0 x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1)) x0))) x2)) x0)).trans ((s4_5 x0 x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1) x2) : (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1)) x0))) x2)) x0) = x2))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x0)) (s4_6 x0 x1).symm) : (op (op x0 (op (op x0 x1) x2)) x0) = (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0)).trans ((s4_14 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0) = x2))
    have s4_21 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (s4_6 x0 x1).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op x0 (i1 x1 x0)) x2)) x0)).trans ((s4_16 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (i1 x1 x0)) x2)) x0) = x2))
    have s4_25 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (s4_16 x0 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0)).trans ((s4_16 x0 (op (op x0 x0) x1) x0) : (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0) = x0))
    have s4_27 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s4_6 x1 x0).symm) : (op x0 x1) = (op (op x1 (i1 x0 x1)) x1)).trans ((s4_25 x1 (i1 x0 x1)) : (op (op x1 (i1 x0 x1)) x1) = x1))
    have s4_32 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((s4_27 x1 x0).symm : x0 = (op x1 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (s4_27 x0 x1).symm) : (op x1 x0) = (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (s4_27 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op x0 x1)) x0))).trans ((s4_21 x0 x0 x1) : (op (op x0 (op x0 x1)) x0) = x1))
    exact (((s4_32 c900 c900).symm : c900 = c900).trans ((s4_32 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x2) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 (op x0 (op (op x1 x2) x0))) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op x0 (op x0 (op (op x1 x2) x0))) x3)) x0) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (op (i2 x0 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (op (i2 x0 x1 x2) x2) x1) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i1 x0 (op (i2 x0 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (i2 x0 x1 x2) x2))) (e9 x0 x1 x2).symm) : (i1 x0 (op (i2 x0 x1 x2) x2)) = (i1 (op (op (i2 x0 x1 x2) x2) x1) (op (i2 x0 x1 x2) x2))).trans ((e8 (op (i2 x0 x1 x2) x2) x1) : (i1 (op (op (i2 x0 x1 x2) x2) x1) (op (i2 x0 x1 x2) x2)) = x1))
  have e41 : ∀ (x0 x2 x3 : M), (op (i2 x0 (i1 x0 x3) x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (i2 x0 h x2) x2), (e20 x0 h x2)⟩) (op (i2 x0 (i1 x0 x3) x2) x2) x3 (e20 x0 (i1 x0 x3) x2)
  obtain ⟨d2, e42⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e42 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (i2 x0 x1 x1) x1))).trans ((e20 x0 x1 x1) : (i1 x0 (op (i2 x0 x1 x1) x1)) = x1))
  have e45 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e42 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e41 x0 (i1 x0 x1) x1) : (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e44 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i1 x1 (d2 x0 x1)))).trans ((e7 (d2 x0 x1) x1) : (op (d2 x0 x1) (i1 x1 (d2 x0 x1))) = x1))
  have e51 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e8 x1 x0).symm) : (d2 x0 (op x1 x0)) = (d2 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e45 (op x1 x0) x1) : (d2 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  obtain ⟨d3, e135⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x1 (op (op x0 x0) x1))) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 (op (op x0 x0) x1))) x0), fun x0 x1 => rfl⟩
  have e137 : ∀ (x0 x1 : M), (op (op x0 (d3 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e135 x1 x0)) : (op (op x0 (d3 x1 x0)) x0) = (op (op x0 (op (op x0 (op x0 (op (op x1 x1) x0))) x1)) x0)).trans ((e6 x0 x1 x1 x1) : (op (op x0 (op (op x0 (op x0 (op (op x1 x1) x0))) x1)) x0) = x1))
  have e147 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (e6 x0 x0 x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1)) x0))) x2)) x0)).trans ((e6 x0 x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1) x2) : (op (op x0 (op (op x0 (op x0 (op (op x0 (op (op x0 (op x0 (op (op x0 x0) x0))) x1)) x0))) x2)) x0) = x2))
  have e152 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x0 x1) := fun x0 x1 => (((e51 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 x0 (op (op x0 (d3 x1 x0)) x0))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e137 x0 x1)) : (d2 x0 (op (op x0 (d3 x1 x0)) x0)) = (d2 x0 x1)))
  have e248 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x0)) (e7 x0 x1).symm) : (op (op x0 (op (op x0 x1) x2)) x0) = (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0)).trans ((e147 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0) = x2))
  have e284 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e248 x0 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0)).trans ((e248 x0 (op (op x0 x0) x1) x0) : (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0) = x0))
  have e337 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e48 x1 x0).symm : x0 = (op (d2 x1 x0) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e152 x1 x0).symm) : (op (d2 x1 x0) x1) = (op (op x1 (d3 x0 x1)) x1))).trans ((e284 x1 (d3 x0 x1)) : (op (op x1 (d3 x0 x1)) x1) = x1))
  intro ua ub
  exact (e337 ua ua).symm.trans (e337 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x1 (op x1 (op (op x2 x3) x1))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

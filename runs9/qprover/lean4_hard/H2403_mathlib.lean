import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op (op x1 (op x0 x0)) x2) x1) x1)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op (op x1 (op x0 x0)) x2) x1) x1)) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x2) x0) x0)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x2) x0) x0)) x0)) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) x0)) x0))) (s2_3 (op x0 (op x1 x1)) x2 x0).symm) : (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) (op (op x2 (op (op (op (op (op x0 (op x1 x1)) (op x2 x2)) x0) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) (op x0 (op x1 x1)))) x0) x0)) x0))).trans ((s2_3 x0 x1 (op (op x2 (op (op (op (op (op x0 (op x1 x1)) (op x2 x2)) x0) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) (op x0 (op x1 x1)))) : (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) (op (op x2 (op (op (op (op (op x0 (op x1 x1)) (op x2 x2)) x0) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) (op x0 (op x1 x1)))) x0) x0)) x0)) = x1))
    have s2_6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op x0 (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op h (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2)))) (s2_5 x2 x0 x1).symm) : (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op x0 (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op (op x2 (op (op x0 (op (op x1 x2) x2)) x2)) (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2)))).trans ((s2_5 (op (op x0 (op (op x1 x2) x2)) x2) x3 x2) : (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op (op x2 (op (op x0 (op (op x1 x2) x2)) x2)) (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = x3))
    have s2_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 x0) (op (op x0 (op (op x1 x0) x0)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 h) (op (op x0 (op (op x1 x0) x0)) x0)))) (s2_5 x0 x0 x1).symm) : (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 x0) (op (op x0 (op (op x1 x0) x0)) x0))) = (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 (op x0 (op (op x0 (op (op x1 x0) x0)) x0))) (op (op x0 (op (op x1 x0) x0)) x0)))).trans ((s2_6 x0 x1 x0 x2) : (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 (op x0 (op (op x0 (op (op x1 x0) x0)) x0))) (op (op x0 (op (op x1 x0) x0)) x0))) = x2))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c900 c910) (op (op c910 (op (op c900 c910) c910)) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c900 c910) c910)) c910) (op h (op (op c910 (op (op c900 c910) c910)) c910)))) s2_4) : (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c900 c910) (op (op c910 (op (op c900 c910) c910)) c910))) = (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c901 c910) (op (op c910 (op (op c900 c910) c910)) c910))))).trans ((s2_7 c910 c900 c901) : (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c901 c910) (op (op c910 (op (op c900 c910) c910)) c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x2) x0) x0)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x2) x0) x0)) x0)) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_12 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) x0)) x0))) (s4_5 (op x0 (op x1 x1)) x2 x0).symm) : (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) (op (op x2 (op (op (op (op (op x0 (op x1 x1)) (op x2 x2)) x0) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) (op x0 (op x1 x1)))) x0) x0)) x0))).trans ((s4_5 x0 x1 (op (op x2 (op (op (op (op (op x0 (op x1 x1)) (op x2 x2)) x0) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) (op x0 (op x1 x1)))) : (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) (op (op x2 (op (op (op (op (op x0 (op x1 x1)) (op x2 x2)) x0) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) (op x0 (op x1 x1)))) x0) x0)) x0)) = x1))
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x0)) x0))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 (op x2 x0)) x0)) = (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0))).trans ((s4_12 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0)) = x1))
    have s4_19 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 h) x0))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x2) x0)) = (op x0 (op (op x1 (op (i1 x2 x0) x0)) x0))).trans ((s4_14 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 (op (i1 x2 x0) x0)) x0)) = x1))
    have s4_22 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (s4_14 x0 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x0 (op (op x1 (op x0 x0)) x0)) x0))).trans ((s4_14 x0 x0 (op x1 (op x0 x0))) : (op x0 (op (op x0 (op (op x1 (op x0 x0)) x0)) x0)) = x0))
    have s4_24 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (s4_6 x1 x0).symm) : (op x0 x1) = (op x0 (op (i1 x1 x0) x0))).trans ((s4_22 x0 (i1 x1 x0)) : (op x0 (op (i1 x1 x0) x0)) = x0))
    have s4_29 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((s4_24 x0 x1).symm : x0 = (op x0 x1)).trans ((congrArg (fun (h : M) => (op x0 h)) (s4_24 x1 x0).symm) : (op x0 x1) = (op x0 (op x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (s4_24 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x1 x0) x0)))).trans ((s4_19 x0 x1 x0) : (op x0 (op (op x1 x0) x0)) = x1))
    exact (((s4_29 c900 c900).symm : c900 = c900).trans ((s4_29 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x2) x0) x0)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x2) x0) x0)) x0)) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e694 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op (op (op (op x0 (op (op x0 x3) (op x0 x3))) x2) x0) x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op (op (op (op x0 (op h h)) x2) x0) x0)) x0), (e8 x0 h x2)⟩) (op (op (op x0 x3) (op (op (op (op x0 (op (op x0 x3) (op x0 x3))) x2) x0) x0)) x0) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e695⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op (op (op x1 (op x0 x0)) x0) x1) x1)) x1) := ⟨fun x0 x1 => (op (op x0 (op (op (op (op x1 (op x0 x0)) x0) x1) x1)) x1), fun x0 x1 => rfl⟩
  have e697 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e695 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x1) x0) x0)) x0))).trans ((e8 x0 x1 x1) : (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x1) x0) x0)) x0)) = x1))
  have e698 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e695 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op (op (op (op x0 (op (op x0 x1) (op x0 x1))) (op x0 x1)) x0) x0)) x0)).trans ((e694 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op (op (op (op x0 (op (op x0 x1) (op x0 x1))) (op x0 x1)) x0) x0)) x0) = x1))
  obtain ⟨d2, e701⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op (op (op x1 (op x0 x0)) x0) x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op (op (op x1 (op x0 x0)) x0) x1) x1)), fun x0 x1 => rfl⟩
  have e703 : ∀ (x0 x1 : M), (op x0 (op (d2 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e701 x1 x0)) : (op x0 (op (d2 x1 x0) x0)) = (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x1) x0) x0)) x0))).trans ((e8 x0 x1 x1) : (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) x1) x0) x0)) x0)) = x1))
  have e708 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) x0)) x0))) (e11 (op x0 (op x1 x1)) x2).symm) : (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) (i2 x2 (op x0 (op x1 x1)))) x0) x0)) x0))).trans ((e8 x0 x1 (i2 x2 (op x0 (op x1 x1)))) : (op x0 (op (op x1 (op (op (op (op x0 (op x1 x1)) (i2 x2 (op x0 (op x1 x1)))) x0) x0)) x0)) = x1))
  have e793 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e698 x1 (op (d2 x0 x1) x1)).symm : (op (d2 x0 x1) x1) = (d1 (op x1 (op (d2 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e703 x1 x0)) : (d1 (op x1 (op (d2 x0 x1) x1)) x1) = (d1 x0 x1)))
  have e1094 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x0)) x0))) (e9 x2 x0).symm) : (op x0 (op (op x1 (op x2 x0)) x0)) = (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0))).trans ((e708 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 (op (op (i1 x2 x0) x0) x0)) x0)) = x1))
  have e1284 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e1094 x0 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x0 (op (op x1 (op x0 x0)) x0)) x0))).trans ((e1094 x0 x0 (op x1 (op x0 x0))) : (op x0 (op (op x0 (op (op x1 (op x0 x0)) x0)) x0)) = x0))
  have e1317 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e697 x1 x0).symm : x0 = (op x1 (d1 x0 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e793 x0 x1).symm) : (op x1 (d1 x0 x1)) = (op x1 (op (d2 x0 x1) x1)))).trans ((e1284 x1 (d2 x0 x1)) : (op x1 (op (d2 x0 x1) x1)) = x1))
  intro ua ub
  exact (e1317 ua ua).symm.trans (e1317 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 (op (op x0 x0) x1)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 (op (op x0 x0) x1)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

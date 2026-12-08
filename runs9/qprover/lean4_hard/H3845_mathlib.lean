import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x0) (op (op x2 x1) (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x0) (op (op x2 x1) (op x1 x1))))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) (op (op x2 x0) (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x1) (op (op x2 x0) (op x0 x0))))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op c900 c900) (op (op c900 c900) (op c900 c900)))))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op h (op (op c900 c900) (op c900 c900)))))) s2_4) : (op c900 (op c900 (op (op c900 c900) (op (op c900 c900) (op c900 c900))))) = (op c900 (op c900 (op (op c901 c901) (op (op c900 c900) (op c900 c900))))))).trans ((s2_3 c900 c901 c900) : (op c900 (op c900 (op (op c901 c901) (op (op c900 c900) (op c900 c900))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) (op (op x2 x0) (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x1) (op (op x2 x0) (op x0 x0))))) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_10 : ∀ (x0 x1 : M), (op (i1 x0) (op (i1 x0) (op (op x1 x1) (op x0 x0)))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (i1 x0) (op (i1 x0) (op (op x1 x1) (op x0 h))))) (s4_6 x0).symm) : (op (i1 x0) (op (i1 x0) (op (op x1 x1) (op x0 x0)))) = (op (i1 x0) (op (i1 x0) (op (op x1 x1) (op x0 (op (i1 x0) (i1 x0))))))).trans ((congrArg (fun (h : M) => (op (i1 x0) (op (i1 x0) (op (op x1 x1) (op h (op (i1 x0) (i1 x0))))))) (s4_6 x0).symm) : (op (i1 x0) (op (i1 x0) (op (op x1 x1) (op x0 (op (i1 x0) (i1 x0)))))) = (op (i1 x0) (op (i1 x0) (op (op x1 x1) (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0)))))))).trans ((s4_5 (i1 x0) x1 (i1 x0)) : (op (i1 x0) (op (i1 x0) (op (op x1 x1) (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0)))))) = x1))
    have s4_12 : ∀ (x0 x1 : M), (op (i1 x0) (op (i1 x0) (op x1 (op x0 x0)))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i1 x0) (op (i1 x0) (op h (op x0 x0))))) (s4_6 x1).symm) : (op (i1 x0) (op (i1 x0) (op x1 (op x0 x0)))) = (op (i1 x0) (op (i1 x0) (op (op (i1 x1) (i1 x1)) (op x0 x0))))).trans ((s4_10 x0 (i1 x1)) : (op (i1 x0) (op (i1 x0) (op (op (i1 x1) (i1 x1)) (op x0 x0)))) = (i1 x1)))
    have s4_15 : ∀ (x0 x1 : M), (op (i1 (i1 x0)) (op (i1 (i1 x0)) (op x1 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i1 (i1 x0)) (op (i1 (i1 x0)) (op x1 h)))) (s4_6 x0).symm) : (op (i1 (i1 x0)) (op (i1 (i1 x0)) (op x1 x0))) = (op (i1 (i1 x0)) (op (i1 (i1 x0)) (op x1 (op (i1 x0) (i1 x0)))))).trans ((s4_12 (i1 x0) x1) : (op (i1 (i1 x0)) (op (i1 (i1 x0)) (op x1 (op (i1 x0) (i1 x0))))) = (i1 x1)))
    have s4_17 : (i1 c900) = (i1 c901) := ((((s4_15 c910 c900).symm : (i1 c900) = (op (i1 (i1 c910)) (op (i1 (i1 c910)) (op c900 c910)))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c910)) (op (i1 (i1 c910)) h))) s4_8) : (op (i1 (i1 c910)) (op (i1 (i1 c910)) (op c900 c910))) = (op (i1 (i1 c910)) (op (i1 (i1 c910)) (op c901 c910))))).trans ((s4_15 c910 c901) : (op (i1 (i1 c910)) (op (i1 (i1 c910)) (op c901 c910))) = (i1 c901)))
    have s4_22 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_17) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_17) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_22 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) (op (op x2 x0) (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x1) (op (op x2 x0) (op x0 x0))))) = x1)
  have e17 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (op (op x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d1 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op (op x0 x1) (op x1 x1)) = (d1 x1 x0))
  have e52 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x1 (i2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e17 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (i2 x0 x1) x1) (op x1 x1))).trans ((e40 (i2 x0 x1) x1) : (op (op (i2 x0 x1) x1) (op x1 x1)) = (d1 x1 (i2 x0 x1))))
  have e72 : ∀ (x0 x1 : M), (d1 x0 (i2 (i2 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => (((e52 (i2 x1 (op x0 x0)) x0).symm : (d1 x0 (i2 (i2 x1 (op x0 x0)) x0)) = (op (i2 x1 (op x0 x0)) (op x0 x0))).trans ((e17 x1 (op x0 x0)) : (op (i2 x1 (op x0 x0)) (op x0 x0)) = x1))
  obtain ⟨d2, e89⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (i2 x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (i2 (i2 x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e91 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e89 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i2 (i2 x1 (op x0 x0)) x0))).trans ((e72 x0 x1) : (d1 x0 (i2 (i2 x1 (op x0 x0)) x0)) = x1))
  have e269 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) (d1 x0 x2)))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x1) (d1 x0 h))))) (e18 x2 x0).symm) : (op x0 (op x0 (op (op x1 x1) (d1 x0 x2)))) = (op x0 (op x0 (op (op x1 x1) (d1 x0 (i2 (op x2 x0) x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x1) h)))) (e52 (op x2 x0) x0).symm) : (op x0 (op x0 (op (op x1 x1) (d1 x0 (i2 (op x2 x0) x0))))) = (op x0 (op x0 (op (op x1 x1) (op (op x2 x0) (op x0 x0))))))).trans ((e14 x0 x1 x2) : (op x0 (op x0 (op (op x1 x1) (op (op x2 x0) (op x0 x0))))) = x1))
  obtain ⟨d3, e271⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x0 x0) (d1 x1 x0))) := ⟨fun x0 x1 => (op x1 (op (op x0 x0) (d1 x1 x0))), fun x0 x1 => rfl⟩
  have e273 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e271 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (op x0 (op (op x1 x1) (d1 x0 x1))))).trans ((e269 x0 x1 x1) : (op x0 (op x0 (op (op x1 x1) (d1 x0 x1)))) = x1))
  have e294 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x1) h)))) (e91 x0 x2).symm) : (op x0 (op x0 (op (op x1 x1) x2))) = (op x0 (op x0 (op (op x1 x1) (d1 x0 (d2 x2 x0)))))).trans ((e269 x0 x1 (d2 x2 x0)) : (op x0 (op x0 (op (op x1 x1) (d1 x0 (d2 x2 x0))))) = x1))
  have e457 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e273 (op x2 x2) x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x2) (d3 x1 (op x2 x2)))))).trans ((e294 x0 x2 (d3 x1 (op x2 x2))) : (op x0 (op x0 (op (op x2 x2) (d3 x1 (op x2 x2))))) = x2))
  intro ua ub
  exact (e457 ua ua ua).symm.trans (e457 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x1 x2)) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x1 x2)) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op (op x0 x1) x0) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op (op x0 x1) x0) x1) (op x2 x1))))) := e0
  have j4 : ∀ (c910 c900 c901 : M), (op (op (op c900 c910) c900) c910) = (op (op (op c901 c910) c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op (op x1 x0) x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op (op x1 x0) x1) x0) (op x2 x0))))) = x1)
    have s4_8 : (op (op (op c900 c910) c900) c910) = (op (op (op c901 c910) c901) c910) := (hyp : (op (op (op c900 c910) c900) c910) = (op (op (op c901 c910) c901) c910))
    have s4_15 : c900 = c901 := ((((s4_5 c910 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op (op (op c900 c910) c900) c910) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op c900 c910)))))) s4_8) : (op c910 (op c910 (op c910 (op (op (op (op c900 c910) c900) c910) (op c900 c910))))) = (op c910 (op c910 (op c910 (op (op (op (op c901 c910) c901) c910) (op c900 c910))))))).trans ((s4_5 c910 c901 c900) : (op c910 (op c910 (op c910 (op (op (op (op c901 c910) c901) c910) (op c900 c910))))) = c901))
    exact (s4_15 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i2 x2 x1) x1) (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op (op x0 x1) x0) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op (op x0 x1) x0) x1) x1) x0 (e4 x1 (op (op (op x0 x1) x0) x1))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op (op x1 x0) x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op (op x1 x0) x1) x0) (op x2 x0))))) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op (op x0 x1) x0) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op (op x0 x1) x0) x1) x1) = x0)
  have e13 : ∀ (x1 x2 : M), (op (op (op (i2 x2 x1) x1) (i2 x2 x1)) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(op (op (op h x1) h) x1), (e10 h x1)⟩) (op (op (op (i2 x2 x1) x1) (i2 x2 x1)) x1) x2 (e10 (i2 x2 x1) x1)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x1), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (d1 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op (op (op x0 x1) x0) x1) = (d1 x0 x1))
  have e17 : ∀ (x0 x1 : M), (d1 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((e14 (i2 x0 x1) x1) : (d1 (i2 x0 x1) x1) = (op (op (op (i2 x0 x1) x1) (i2 x0 x1)) x1)).trans ((e13 x1 x0) : (op (op (op (i2 x0 x1) x1) (i2 x0 x1)) x1) = x0))
  have e35 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (d1 x1 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op h (op x2 x0)))))) (e15 x1 x0).symm) : (op x0 (op x0 (op x0 (op (d1 x1 x0) (op x2 x0))))) = (op x0 (op x0 (op x0 (op (op (op (op x1 x0) x1) x0) (op x2 x0)))))).trans ((e6 x0 x1 x2) : (op x0 (op x0 (op x0 (op (op (op (op x1 x0) x1) x0) (op x2 x0))))) = x1))
  have e36 : ∀ (x0 x2 x3 : M), (op x0 (op x0 (op (d1 (op x0 x3) x0) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op x0 (op (d1 h x0) (op x2 x0)))), (e35 x0 h x2)⟩) (op x0 (op x0 (op (d1 (op x0 x3) x0) (op x2 x0)))) x3 (e35 x0 (op x0 x3) x2)
  obtain ⟨d2, e37⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op x1 (op (d1 x0 x1) (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x1 (op (d1 x0 x1) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e39 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e37 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op x0 (op (d1 x1 x0) (op x1 x0)))))).trans ((e35 x0 x1 x1) : (op x0 (op x0 (op x0 (op (d1 x1 x0) (op x1 x0))))) = x1))
  have e41 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 (op x0 x1) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e36 x0 x2 x1) : (op x0 (op x0 (op (d1 (op x0 x1) x0) (op x2 x0)))) = x1)
  obtain ⟨d5, e104⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e105 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d5 x1 x0) := fun x0 x1 => ((e104 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d5 x1 x0))
  have e226 : ∀ (x0 x2 x3 : M), (op x0 (op x0 (op x0 (op (d1 x3 x0) (op x2 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op (d1 h x0) (op x2 x0))))) (fun (h : M) => ⟨(op x0 h), (e41 x0 h x2)⟩) (op x0 (op x0 (op x0 (op (d1 x3 x0) (op x2 x0))))) x3 (e41 x0 (op x0 (op x0 (op (d1 x3 x0) (op x2 x0)))) x2)
  have e227 : ∀ (x0 x1 x2 : M), (d5 (op (d1 x0 x1) (op x2 x1)) x1) = x0 := fun x0 x1 x2 => (((e105 x1 (op (d1 x0 x1) (op x2 x1))).symm : (d5 (op (d1 x0 x1) (op x2 x1)) x1) = (op x1 (op x1 (op x1 (op (d1 x0 x1) (op x2 x1)))))).trans ((e226 x1 x2 x0) : (op x1 (op x1 (op x1 (op (d1 x0 x1) (op x2 x1))))) = x0))
  have e263 : ∀ (x0 x1 x2 : M), (d5 (op (d1 x0 x1) (d1 x2 x1)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 (op (d1 x0 x1) h) x1)) (e15 x2 x1).symm) : (d5 (op (d1 x0 x1) (d1 x2 x1)) x1) = (d5 (op (d1 x0 x1) (op (op (op x2 x1) x2) x1)) x1)).trans ((e227 x0 x1 (op (op x2 x1) x2)) : (d5 (op (d1 x0 x1) (op (op (op x2 x1) x2) x1)) x1) = x0))
  have e460 : ∀ (x0 x1 x2 : M), (d5 (op (d1 x0 x1) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 (op (d1 x0 x1) h) x1)) (e17 x2 x1).symm) : (d5 (op (d1 x0 x1) x2) x1) = (d5 (op (d1 x0 x1) (d1 (i2 x2 x1) x1)) x1)).trans ((e263 x0 x1 (i2 x2 x1)) : (d5 (op (d1 x0 x1) (d1 (i2 x2 x1) x1)) x1) = x0))
  have e473 : ∀ (x0 x1 x2 : M), (d5 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x1)) (e39 (d1 x2 x1) x0).symm) : (d5 x0 x1) = (d5 (op (d1 x2 x1) (d2 x0 (d1 x2 x1))) x1)).trans ((e460 x2 x1 (d2 x0 (d1 x2 x1))) : (d5 (op (d1 x2 x1) (d2 x0 (d1 x2 x1))) x1) = x2))
  intro ua ub
  exact (e473 ua ua ua).symm.trans (e473 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op (op x0 x1) x0) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

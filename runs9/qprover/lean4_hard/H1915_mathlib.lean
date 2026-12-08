import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 (op x2 x1))) (op (op x0 x3) (op x3 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 (op x2 x1))) (op (op x0 x3) (op x3 x1)))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 c910)) = (op c901 (op c911 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 (op x2 x0))) (op (op x1 x3) (op x3 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x0 (op x1 (op x2 x0))) (op (op x1 x3) (op x3 x0)))) = x1)
    have s2_4 : (op c900 (op c911 c910)) = (op c901 (op c911 c910)) := (hyp : (op c900 (op c911 c910)) = (op c901 (op c911 c910)))
    have s2_5 : ∀ (x0 : M), (op c910 (op (op c910 (op c901 (op c911 c910))) (op (op c900 x0) (op x0 c910)))) = c900 := fun x0 => (((congrArg (fun (h : M) => (op c910 (op (op c910 h) (op (op c900 x0) (op x0 c910))))) s2_4.symm) : (op c910 (op (op c910 (op c901 (op c911 c910))) (op (op c900 x0) (op x0 c910)))) = (op c910 (op (op c910 (op c900 (op c911 c910))) (op (op c900 x0) (op x0 c910))))).trans ((s2_3 c910 c900 c911 x0) : (op c910 (op (op c910 (op c900 (op c911 c910))) (op (op c900 x0) (op x0 c910)))) = c900))
    have s2_10 : c900 = c901 := ((((s2_5 (op c911 c910)).symm : c900 = (op c910 (op (op c910 (op c901 (op c911 c910))) (op (op c900 (op c911 c910)) (op (op c911 c910) c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 (op c901 (op c911 c910))) (op h (op (op c911 c910) c910))))) s2_4) : (op c910 (op (op c910 (op c901 (op c911 c910))) (op (op c900 (op c911 c910)) (op (op c911 c910) c910)))) = (op c910 (op (op c910 (op c901 (op c911 c910))) (op (op c901 (op c911 c910)) (op (op c911 c910) c910)))))).trans ((s2_3 c910 c901 c911 (op c911 c910)) : (op c910 (op (op c910 (op c901 (op c911 c910))) (op (op c901 (op c911 c910)) (op (op c911 c910) c910)))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op x2 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 x1))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 x1))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c910 (op c900 c911)) = (op c910 (op c901 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 (op x2 x0))) (op (op x1 x3) (op x3 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x0 (op x1 (op x2 x0))) (op (op x1 x3) (op x3 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1 x2) (op x2 x1)) = x0 := fun x0 x1 x2 => ((e2 x1 x2 x0) : (op (i1 x0 x1 x2) (op x2 x1)) = x0)
    have s4_9 : ∀ (x0 x1 x2 x3 : M), (op (i1 x0 (op x1 x2) (i1 x3 x2 x1)) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (i1 x0 (op x1 x2) (i1 x3 x2 x1)) h)) (s4_6 x3 x2 x1).symm) : (op (i1 x0 (op x1 x2) (i1 x3 x2 x1)) x3) = (op (i1 x0 (op x1 x2) (i1 x3 x2 x1)) (op (i1 x3 x2 x1) (op x1 x2)))).trans ((s4_6 x0 (op x1 x2) (i1 x3 x2 x1)) : (op (i1 x0 (op x1 x2) (i1 x3 x2 x1)) (op (i1 x3 x2 x1) (op x1 x2))) = x0))
    have s4_48 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 x2)) (op (op x1 x3) (op x3 x0)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op x1 h)) (op (op x1 x3) (op x3 x0))))) (s4_9 x2 x0 x0 x0).symm) : (op x0 (op (op x0 (op x1 x2)) (op (op x1 x3) (op x3 x0)))) = (op x0 (op (op x0 (op x1 (op (i1 x2 (op x0 x0) (i1 x0 x0 x0)) x0))) (op (op x1 x3) (op x3 x0))))).trans ((s4_5 x0 x1 (i1 x2 (op x0 x0) (i1 x0 x0 x0)) x3) : (op x0 (op (op x0 (op x1 (op (i1 x2 (op x0 x0) (i1 x0 x0 x0)) x0))) (op (op x1 x3) (op x3 x0)))) = x1))
    have s4_88 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 x1) (op (op x2 x3) (op x3 x0)))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) (op (op x2 x3) (op x3 x0))))) (s4_48 x2 x1 x0 x0).symm) : (op x0 (op (op x0 x1) (op (op x2 x3) (op x3 x0)))) = (op x0 (op (op x0 (op x2 (op (op x2 (op x1 x0)) (op (op x1 x0) (op x0 x2))))) (op (op x2 x3) (op x3 x0))))).trans ((s4_48 x0 x2 (op (op x2 (op x1 x0)) (op (op x1 x0) (op x0 x2))) x3) : (op x0 (op (op x0 (op x2 (op (op x2 (op x1 x0)) (op (op x1 x0) (op x0 x2))))) (op (op x2 x3) (op x3 x0)))) = x2))
    have s4_112 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op (op x2 x3) (op x3 x0)))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x3) (op x3 x0))))) (s4_88 x0 x0 x1 x0).symm) : (op x0 (op x1 (op (op x2 x3) (op x3 x0)))) = (op x0 (op (op x0 (op (op x0 x0) (op (op x1 x0) (op x0 x0)))) (op (op x2 x3) (op x3 x0))))).trans ((s4_88 x0 (op (op x0 x0) (op (op x1 x0) (op x0 x0))) x2 x3) : (op x0 (op (op x0 (op (op x0 x0) (op (op x1 x0) (op x0 x0)))) (op (op x2 x3) (op x3 x0)))) = x2))
    have s4_115 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_6 x1 (op x0 x0) (op x2 x0)).symm) : (op x0 x1) = (op x0 (op (i1 x1 (op x0 x0) (op x2 x0)) (op (op x2 x0) (op x0 x0))))).trans ((s4_112 x0 (i1 x1 (op x0 x0) (op x2 x0)) x2 x0) : (op x0 (op (i1 x1 (op x0 x0) (op x2 x0)) (op (op x2 x0) (op x0 x0)))) = x2))
    exact (((s4_115 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_115 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op x1 (op (i2 x3 x1 x2) x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x0 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x0 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 (op x2 x0))) (op (op x1 x3) (op x3 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x0 (op x1 (op x2 x0))) (op (op x1 x3) (op x3 x0)))) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (i2 x1 x0 x2) x2)) = x1 := fun x0 x1 x2 => ((e4 x0 x2 x1) : (op x0 (op (i2 x1 x0 x2) x2)) = x1)
  have e15 : ∀ (x0 x2 x3 : M), (op (i2 (op x0 x3) x0 x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (i2 h x0 x2) x2), (e9 x0 h x2)⟩) (op (i2 (op x0 x3) x0 x2) x2) x3 (e9 x0 (op x0 x3) x2)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (i2 x0 x1 x0) x0) := ⟨fun x0 x1 => (op (i2 x0 x1 x0) x0), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (i2 x1 x0 x1) x1))).trans ((e9 x0 x1 x1) : (op x0 (op (i2 x1 x0 x1) x1)) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (i2 (op x0 x1) x0 (op x0 x1)) (op x0 x1))).trans ((e15 x0 (op x0 x1) x1) : (op (i2 (op x0 x1) x0 (op x0 x1)) (op x0 x1)) = x1))
  have e20 : ∀ (x0 x1 x2 : M), (op (i2 (op x0 x1) x0 x2) x2) = x1 := fun x0 x1 x2 => ((e15 x0 x2 x1) : (op (i2 (op x0 x1) x0 x2) x2) = x1)
  have e30 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) x2) = (d1 x0 x1) := fun x0 x1 x2 => (((e19 x1 (op (i2 x0 x1 x2) x2)).symm : (op (i2 x0 x1 x2) x2) = (d1 (op x1 (op (i2 x0 x1 x2) x2)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e9 x1 x0 x2)) : (d1 (op x1 (op (i2 x0 x1 x2) x2)) x1) = (d1 x0 x1)))
  have e41 : ∀ (x0 x1 x2 : M), (d1 x0 (i2 (op x1 x0) x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i2 (op x1 x0) x1 x2))) (e20 x1 x0 x2).symm) : (d1 x0 (i2 (op x1 x0) x1 x2)) = (d1 (op (i2 (op x1 x0) x1 x2) x2) (i2 (op x1 x0) x1 x2))).trans ((e19 (i2 (op x1 x0) x1 x2) x2) : (d1 (op (i2 (op x1 x0) x1 x2) x2) (i2 (op x1 x0) x1 x2)) = x2))
  obtain ⟨d2, e78⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (op x0 x1) x0 x0) := ⟨fun x0 x1 => (i2 (op x0 x1) x0 x0), fun x0 x1 => rfl⟩
  have e80 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e78 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i2 (op x1 x0) x1 x1))).trans ((e41 x0 x1 x1) : (d1 x0 (i2 (op x1 x0) x1 x1)) = x1))
  have e87 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e80 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (d1 x1 (d2 x0 x1)))).trans ((e18 (d2 x0 x1) x1) : (op (d2 x0 x1) (d1 x1 (d2 x0 x1))) = x1))
  have e540 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 x2)) (op (op x1 x3) (op x3 x0)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op x1 h)) (op (op x1 x3) (op x3 x0))))) (e87 x0 x2).symm) : (op x0 (op (op x0 (op x1 x2)) (op (op x1 x3) (op x3 x0)))) = (op x0 (op (op x0 (op x1 (op (d2 x0 x2) x0))) (op (op x1 x3) (op x3 x0))))).trans ((e6 x0 x1 (d2 x0 x2) x3) : (op x0 (op (op x0 (op x1 (op (d2 x0 x2) x0))) (op (op x1 x3) (op x3 x0)))) = x1))
  have e609 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 x1) (op (op x2 x3) (op x3 x0)))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) (op (op x2 x3) (op x3 x0))))) (e18 x2 x1).symm) : (op x0 (op (op x0 x1) (op (op x2 x3) (op x3 x0)))) = (op x0 (op (op x0 (op x2 (d1 x1 x2))) (op (op x2 x3) (op x3 x0))))).trans ((e540 x0 x2 (d1 x1 x2) x3) : (op x0 (op (op x0 (op x2 (d1 x1 x2))) (op (op x2 x3) (op x3 x0)))) = x2))
  obtain ⟨d5, e652⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op x0 x0) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e654 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (d5 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x1) h))) (e652 x2 x0)) : (op x0 (op (op x0 x1) (d5 x2 x0))) = (op x0 (op (op x0 x1) (op (op x2 x2) (op x2 x0))))).trans ((e609 x0 x1 x2 x2) : (op x0 (op (op x0 x1) (op (op x2 x2) (op x2 x0)))) = x2))
  have e704 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d5 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (d5 x2 x0)))) (e18 x0 x1).symm) : (op x0 (op x1 (d5 x2 x0))) = (op x0 (op (op x0 (d1 x1 x0)) (d5 x2 x0)))).trans ((e654 x0 (d1 x1 x0) x2) : (op x0 (op (op x0 (d1 x1 x0)) (d5 x2 x0))) = x2))
  have e876 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 h)) (e30 x1 x2 (d5 x3 x0)).symm) : (op x0 (d1 x1 x2)) = (op x0 (op (i2 x1 x2 (d5 x3 x0)) (d5 x3 x0)))).trans ((e704 x0 (i2 x1 x2 (d5 x3 x0)) x3) : (op x0 (op (i2 x1 x2 (d5 x3 x0)) (d5 x3 x0))) = x3))
  intro ua ub
  exact (e876 ua ua ua ua).symm.trans (e876 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 (op x2 x1))) (op (op x0 x3) (op x3 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op x2 x2))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op x2 x2)))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x0 (op x2 x2)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x2) (op x0 (op x2 x2)))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op (op c900 c900) (op c900 (op c900 c900))))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 (op c900 c900))))) s2_4) : (op c900 (op (op c900 c900) (op c900 (op c900 c900)))) = (op c900 (op (op c901 c901) (op c900 (op c900 c900)))))).trans ((congrArg (fun (h : M) => (op c900 (op (op c901 c901) (op c900 h)))) s2_4) : (op c900 (op (op c901 c901) (op c900 (op c900 c900)))) = (op c900 (op (op c901 c901) (op c900 (op c901 c901)))))).trans ((s2_3 c900 c901 c901) : (op c900 (op (op c901 c901) (op c900 (op c901 c901)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x0 (op x2 x2)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x2) (op x0 (op x2 x2)))) = x1)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_11 : c900 = c901 := ((((s4_5 c900 c900 c910).symm : c900 = (op c900 (op (op c900 c910) (op c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 (op c910 c910))))) s4_8) : (op c900 (op (op c900 c910) (op c900 (op c910 c910)))) = (op c900 (op (op c901 c910) (op c900 (op c910 c910)))))).trans ((s4_5 c900 c901 c910) : (op c900 (op (op c901 c910) (op c900 (op c910 c910)))) = c901))
    exact (s4_11 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x0 (op x2 x2)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x2) (op x0 (op x2 x2)))) = x1)
  have e15 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e17 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e38 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x2) (op x0 (op x2 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x2) (op x0 (op x2 x2))), (e14 x0 h x2)⟩) (op (op (op x0 x3) x2) (op x0 (op x2 x2))) x3 (e14 x0 (op x0 x3) x2)
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x1 (op x0 x0))) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 (op x0 x0))), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 (op x0 x0))) = (d1 x0 x1) := fun x0 x1 => ((e39 x0 x1).symm : (op (op x0 x0) (op x1 (op x0 x0))) = (d1 x0 x1))
  have e41 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e39 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x1) (op x0 (op x1 x1))))).trans ((e14 x0 x1 x1) : (op x0 (op (op x1 x1) (op x0 (op x1 x1)))) = x1))
  have e42 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e39 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 x1)) (op x0 (op (op x0 x1) (op x0 x1))))).trans ((e38 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 x1)) (op x0 (op (op x0 x1) (op x0 x1)))) = x1))
  have e44 : ∀ (x0 x2 x3 : M), (op (op x0 (op x3 (op x0 (op x2 x2)))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x0 (op x2 x2))))) (fun (h : M) => ⟨(op h x2), (e14 x0 h x2)⟩) (op (op x0 (op x3 (op x0 (op x2 x2)))) x2) x3 (e14 x0 (op x0 (op x3 (op x0 (op x2 x2)))) x2)
  have e45 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x0 (op x2 x2)))) x2) = x1 := fun x0 x1 x2 => ((e44 x0 x2 x1) : (op (op x0 (op x1 (op x0 (op x2 x2)))) x2) = x1)
  have e46 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x1))) = (i1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 (op x0 h)))) (e15 x1).symm) : (op x0 (op x1 (op x0 x1))) = (op x0 (op x1 (op x0 (op (i1 x1) (i1 x1)))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x0 (op (i1 x1) (i1 x1)))))) (e15 x1).symm) : (op x0 (op x1 (op x0 (op (i1 x1) (i1 x1))))) = (op x0 (op (op (i1 x1) (i1 x1)) (op x0 (op (i1 x1) (i1 x1))))))).trans ((e14 x0 (i1 x1) (i1 x1)) : (op x0 (op (op (i1 x1) (i1 x1)) (op x0 (op (i1 x1) (i1 x1))))) = (i1 x1)))
  have e55 : ∀ (x0 x1 : M), (i2 x0 (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d1 x0 x1))) (e41 x1 x0).symm) : (i2 x0 (d1 x0 x1)) = (i2 (op x1 (d1 x0 x1)) (d1 x0 x1))).trans ((e18 x1 (d1 x0 x1)) : (i2 (op x1 (d1 x0 x1)) (d1 x0 x1)) = x1))
  have e60 : ∀ (x0 x1 : M), (d1 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i2 x0 x1))) (e17 x0 x1).symm) : (d1 x0 (i2 x0 x1)) = (d1 (op (i2 x0 x1) x1) (i2 x0 x1))).trans ((e42 (i2 x0 x1) x1) : (d1 (op (i2 x0 x1) x1) (i2 x0 x1)) = x1))
  have e62 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (i1 x0) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e15 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (op (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (op h (op x1 (op (i1 x0) (i1 x0))))) (e15 x0).symm) : (op x0 (op x1 (op (i1 x0) (i1 x0)))) = (op (op (i1 x0) (i1 x0)) (op x1 (op (i1 x0) (i1 x0)))))).trans ((e40 (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (op x1 (op (i1 x0) (i1 x0)))) = (d1 (i1 x0) x1)))
  have e104 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i2 x0 x1) (op x1 h))) (e17 x0 x1).symm) : (op (i2 x0 x1) (op x1 x0)) = (op (i2 x0 x1) (op x1 (op (i2 x0 x1) x1)))).trans ((e46 (i2 x0 x1) x1) : (op (i2 x0 x1) (op x1 (op (i2 x0 x1) x1))) = (i1 x1)))
  have e114 : ∀ (x0 : M), (op (op x0 (i1 x0)) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e46 x0 x0).symm) : (op (op x0 (i1 x0)) x0) = (op (op x0 (op x0 (op x0 (op x0 x0)))) x0)).trans ((e45 x0 x0 x0) : (op (op x0 (op x0 (op x0 (op x0 x0)))) x0) = x0))
  have e117 : ∀ (x0 : M), (op x0 (i1 x0)) = (i2 x0 x0) := fun x0 => (((e18 (op x0 (i1 x0)) x0).symm : (op x0 (i1 x0)) = (i2 (op (op x0 (i1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e114 x0)) : (i2 (op (op x0 (i1 x0)) x0) x0) = (i2 x0 x0)))
  have e136 : ∀ (x0 x1 : M), (d1 (i1 x0) (i2 x1 x0)) = (op x0 x1) := fun x0 x1 => (((e62 x0 (i2 x1 x0)).symm : (d1 (i1 x0) (i2 x1 x0)) = (op x0 (op (i2 x1 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e17 x1 x0)) : (op x0 (op (i2 x1 x0) x0)) = (op x0 x1)))
  have e162 : ∀ (x0 x1 : M), (op (i2 x0 x0) x1) = (i2 (op x1 x1) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e117 x0).symm) : (op (i2 x0 x0) x1) = (op (op x0 (i1 x0)) x1)).trans ((congrArg (fun (h : M) => (op (op x0 h) x1)) (e104 (op x1 x1) x0).symm) : (op (op x0 (i1 x0)) x1) = (op (op x0 (op (i2 (op x1 x1) x0) (op x0 (op x1 x1)))) x1))).trans ((e45 x0 (i2 (op x1 x1) x0) x1) : (op (op x0 (op (i2 (op x1 x1) x0) (op x0 (op x1 x1)))) x1) = (i2 (op x1 x1) x0)))
  have e167 : ∀ (x0 : M), (i2 x0 x0) = x0 := fun x0 => ((((e117 x0).symm : (i2 x0 x0) = (op x0 (i1 x0))).trans ((e136 x0 (i1 x0)).symm : (op x0 (i1 x0)) = (d1 (i1 x0) (i2 (i1 x0) x0)))).trans ((e60 (i1 x0) x0) : (d1 (i1 x0) (i2 (i1 x0) x0)) = x0))
  have e168 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e167 x0).symm) : (op x0 x0) = (op (i2 x0 x0) x0)).trans ((e17 x0 x0) : (op (i2 x0 x0) x0) = x0))
  have e173 : ∀ (x0 : M), (i1 x0) = x0 := fun x0 => (((((e104 x0 x0).symm : (i1 x0) = (op (i2 x0 x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (i2 x0 x0) h)) (e168 x0)) : (op (i2 x0 x0) (op x0 x0)) = (op (i2 x0 x0) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e167 x0)) : (op (i2 x0 x0) x0) = (op x0 x0))).trans ((e168 x0) : (op x0 x0) = x0))
  have e174 : ∀ (x0 x1 : M), (d1 x0 (i2 x1 x0)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i2 x1 x0))) (e173 x0).symm) : (d1 x0 (i2 x1 x0)) = (d1 (i1 x0) (i2 x1 x0))).trans ((e136 x0 x1) : (d1 (i1 x0) (i2 x1 x0)) = (op x0 x1)))
  have e176 : ∀ (x0 x1 : M), (i2 x0 (op x0 x1)) = (i2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e174 x0 x1).symm) : (i2 x0 (op x0 x1)) = (i2 x0 (d1 x0 (i2 x1 x0)))).trans ((e55 x0 (i2 x1 x0)) : (i2 x0 (d1 x0 (i2 x1 x0))) = (i2 x1 x0)))
  have e178 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) x1) = (i2 x1 x0) := fun x0 x1 => (((e176 x1 (d1 x0 x1)).symm : (i2 (d1 x0 x1) x1) = (i2 x1 (op x1 (d1 x0 x1)))).trans ((congrArg (fun (h : M) => (i2 x1 h)) (e41 x1 x0)) : (i2 x1 (op x1 (d1 x0 x1))) = (i2 x1 x0)))
  have e206 : ∀ (x0 x1 : M), (op x0 x1) = (i2 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e167 x0).symm) : (op x0 x1) = (op (i2 x0 x0) x1)).trans ((e162 x0 x1) : (op (i2 x0 x0) x1) = (i2 (op x1 x1) x0))).trans ((congrArg (fun (h : M) => (i2 h x0)) (e168 x1)) : (i2 (op x1 x1) x0) = (i2 x1 x0)))
  have e207 : ∀ (x0 x1 : M), (i2 x0 (i2 x1 x0)) = x1 := fun x0 x1 => (((e206 (i2 x1 x0) x0).symm : (i2 x0 (i2 x1 x0)) = (op (i2 x1 x0) x0)).trans ((e17 x1 x0) : (op (i2 x1 x0) x0) = x1))
  have e210 : ∀ (x0 x1 : M), (i2 x0 x1) = x1 := fun x0 x1 => ((((e178 x1 x0).symm : (i2 x0 x1) = (i2 (d1 x1 x0) x0)).trans ((congrArg (fun (h : M) => (i2 (d1 x1 x0) h)) (e55 x1 x0).symm) : (i2 (d1 x1 x0) x0) = (i2 (d1 x1 x0) (i2 x1 (d1 x1 x0))))).trans ((e207 (d1 x1 x0) x1) : (i2 (d1 x1 x0) (i2 x1 (d1 x1 x0))) = x1))
  have e219 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e210 x1 x0).symm : x0 = (i2 x1 x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e210 x0 x1).symm) : (i2 x1 x0) = (i2 (i2 x0 x1) x0))).trans ((congrArg (fun (h : M) => (i2 h x0)) (e206 x1 x0).symm) : (i2 (i2 x0 x1) x0) = (i2 (op x1 x0) x0))).trans ((e18 x1 x0) : (i2 (op x1 x0) x0) = x1))
  intro ua ub
  exact (e219 ua ua).symm.trans (e219 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x2) (op x1 (op x2 x2))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

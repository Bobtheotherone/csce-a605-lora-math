import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 (op x1 x0))) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op c910 (op c910 c900))) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) (op c910 h)) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 c900) (op c910 (op c910 c900))) c910) (op c910 c910)) = (op (op (op (op c910 c900) (op c910 (op c910 c901))) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c900) (op c910 (op c910 c901))) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e21 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (op x0 (op x0 (op x3 (op x0 x0))))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 x1) (op x0 (op x0 h))) x0), (e6 x0 x1 h)⟩) (op (op (op x0 x1) (op x0 (op x0 (op x3 (op x0 x0))))) x0) x3 (e6 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x0) (op x1 (op x1 x0))) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x1 (op x1 x0))) x1), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e22 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 x0) (op x1 (op x1 x0))) x1) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op x1 x0) (op x1 (op x1 x0))) x1) (op x1 x1)) = x0))
  have e25 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e22 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x0 (op x1 x1))) (op x1 (op x1 (op x0 (op x1 x1))))) x1)).trans ((e21 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x0 (op x1 x1))) (op x1 (op x1 (op x0 (op x1 x1))))) x1) = x0))
  have e26 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2 := fun x0 x1 x2 => ((e21 x0 x1 x2) : (op (op (op x0 x1) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2)
  have e47 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e24 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  obtain ⟨d3, e65⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e66 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e65 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e86 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e66 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e25 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e114 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e47 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e25 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e227 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e114 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e114 (d1 x3 x2) x1 x2)
  obtain ⟨d5, e228⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e230 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e228 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e114 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e231 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e228 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e227 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e238 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e230 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d5 x0 x1) x1) (op x1 x1))).trans ((e24 (d5 x0 x1) x1) : (op (d1 (d5 x0 x1) x1) (op x1 x1)) = (d5 x0 x1)))
  have e251 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e86 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d1 (d3 x0 x1) x1) x1)).trans ((e231 (d3 x0 x1) x1) : (d5 (d1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e528 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (op x0 (d5 x2 x0)))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 (op x0 h))) x0)) (e238 x2 x0).symm) : (op (op (op x0 x1) (op x0 (op x0 (d5 x2 x0)))) x0) = (op (op (op x0 x1) (op x0 (op x0 (op x2 (op x0 x0))))) x0)).trans ((e26 x0 x1 x2) : (op (op (op x0 x1) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2))
  have e529 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op x0 (op x0 (d5 (op x3 x0) x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x1) (op x0 (op x0 (d5 h x0)))), (e528 x0 x1 h)⟩) (op (op x0 x1) (op x0 (op x0 (d5 (op x3 x0) x0)))) x3 (e528 x0 x1 (op x3 x0))
  obtain ⟨d6, e530⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op x1 x0) (op x1 (op x1 (d5 x0 x1)))) := ⟨fun x0 x1 => (op (op x1 x0) (op x1 (op x1 (d5 x0 x1)))), fun x0 x1 => rfl⟩
  have e532 : ∀ (x0 x1 : M), (op (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e530 x0 x1)) : (op (d6 x0 x1) x1) = (op (op (op x1 x0) (op x1 (op x1 (d5 x0 x1)))) x1)).trans ((e528 x1 x0 x0) : (op (op (op x1 x0) (op x1 (op x1 (d5 x0 x1)))) x1) = x0))
  have e534 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (op x0 (d3 x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) (op x0 (op x0 h)))) (e251 x2 x0).symm) : (op (op x0 x1) (op x0 (op x0 (d3 x2 x0)))) = (op (op x0 x1) (op x0 (op x0 (d5 (op x2 x0) x0))))).trans ((e529 x0 x1 x2) : (op (op x0 x1) (op x0 (op x0 (d5 (op x2 x0) x0)))) = x2))
  obtain ⟨d9, e807⟩ : ∃ d9 : M → M → M, ∀ (x0 x1 : M), (d9 x0 x1) = (op x1 (op x1 (d3 x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (d3 x0 x1))), fun x0 x1 => rfl⟩
  have e809 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d9 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e807 x2 x0)) : (op (op x0 x1) (d9 x2 x0)) = (op (op x0 x1) (op x0 (op x0 (d3 x2 x0))))).trans ((e534 x0 x1 x2) : (op (op x0 x1) (op x0 (op x0 (d3 x2 x0)))) = x2))
  have e854 : ∀ (x0 x1 x2 : M), (op x0 (d9 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d9 x1 x2))) (e7 x2 x0).symm) : (op x0 (d9 x1 x2)) = (op (op x2 (i1 x0 x2)) (d9 x1 x2))).trans ((e809 x2 (i1 x0 x2) x1) : (op (op x2 (i1 x0 x2)) (d9 x1 x2)) = x1))
  have e957 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e532 x0 (d9 x1 x0)).symm : x0 = (op (d6 x0 (d9 x1 x0)) (d9 x1 x0))).trans ((e854 (d6 x0 (d9 x1 x0)) x1 x0) : (op (d6 x0 (d9 x1 x0)) (d9 x1 x0)) = x1))
  intro ua ub
  exact (e957 ua ua).symm.trans (e957 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

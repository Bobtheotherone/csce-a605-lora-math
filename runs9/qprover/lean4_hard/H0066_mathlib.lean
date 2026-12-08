import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op x1 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op x1 (op x1 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op c900 c910) c900)) = (op c901 (op (op c901 c910) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x0) x1)) (op x2 (op x0 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x0) x1)) (op x2 (op x0 (op x0 x0))))) = x1)
    have s2_4 : (op c900 (op (op c900 c910) c900)) = (op c901 (op (op c901 c910) c901)) := (hyp : (op c900 (op (op c900 c910) c900)) = (op c901 (op (op c901 c910) c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op (op c900 c910) c900)) (op c900 (op c910 (op c910 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 (op c910 (op c910 c910)))))) s2_4) : (op c910 (op (op c900 (op (op c900 c910) c900)) (op c900 (op c910 (op c910 c910))))) = (op c910 (op (op c901 (op (op c901 c910) c901)) (op c900 (op c910 (op c910 c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op (op c901 c910) c901)) (op c900 (op c910 (op c910 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op (i1 x2 x1) x1) (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x0 x1) x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x0 x1) x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x0 x1) x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op (op x0 x1) x0)) x1) x0 (e2 x1 (op x0 (op (op x0 x1) x0)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x0) x1)) (op x2 (op x0 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x0) x1)) (op x2 (op x0 (op x0 x0))))) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x0 x1) x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op (op x0 x1) x0)) x1) = x0)
  have e17 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op (i1 x2 x1) x1) (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op (op h x1) h)), (e10 h x1)⟩) (op (i1 x2 x1) (op (op (i1 x2 x1) x1) (i1 x2 x1))) x2 (e10 (i1 x2 x1) x1)
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x0)) = (d1 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op x0 (op (op x0 x1) x0)) = (d1 x0 x1))
  have e20 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e18 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op x0 (op (op x0 x1) x0)) x1)).trans ((e10 x0 x1) : (i1 (op x0 (op (op x0 x1) x0)) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e18 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (op (i1 x0 x1) x1) (i1 x0 x1)))).trans ((e17 x1 x0) : (op (i1 x0 x1) (op (op (i1 x0 x1) x1) (i1 x0 x1))) = x0))
  have e39 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op x2 (op x0 (op x0 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 (op x0 (op x0 x0)))))) (e19 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op x2 (op x0 (op x0 x0))))) = (op x0 (op (op x1 (op (op x1 x0) x1)) (op x2 (op x0 (op x0 x0)))))).trans ((e8 x0 x1 x2) : (op x0 (op (op x1 (op (op x1 x0) x1)) (op x2 (op x0 (op x0 x0))))) = x1))
  have e40 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op x2 (op x0 (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op x2 (op x0 (op x0 x0)))), (e39 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op x2 (op x0 (op x0 x0)))) x3 (e39 x0 (op x0 x3) x2)
  obtain ⟨d2, e41⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op x0 (op x1 (op x1 x1)))) := ⟨fun x0 x1 => (op (d1 x0 x1) (op x0 (op x1 (op x1 x1)))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op x1 (op x0 (op x0 x0)))))).trans ((e39 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op x1 (op x0 (op x0 x0))))) = x1))
  have e44 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e41 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op x0 x1) (op x0 (op x0 x0))))).trans ((e40 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op x0 x1) (op x0 (op x0 x0)))) = x1))
  have e56 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 x0 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e43 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x0 (d2 x1 x0)) x0))).trans ((e19 x0 (d2 x1 x0)) : (op x0 (op (op x0 (d2 x1 x0)) x0)) = (d1 x0 (d2 x1 x0))))
  have e104 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op x2 (d1 x0 (d2 x0 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) (op x2 h)))) (e56 x0 x0).symm) : (op x0 (op (d1 x1 x0) (op x2 (d1 x0 (d2 x0 x0))))) = (op x0 (op (d1 x1 x0) (op x2 (op x0 (op x0 x0)))))).trans ((e39 x0 x1 x2) : (op x0 (op (d1 x1 x0) (op x2 (op x0 (op x0 x0))))) = x1))
  have e105 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op x2 (d1 x0 (d2 x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op x2 (d1 x0 (d2 x0 x0)))), (e104 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op x2 (d1 x0 (d2 x0 x0)))) x3 (e104 x0 (op x0 x3) x2)
  have e106 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op x2 (d1 x0 (d2 x0 x0)))) = x1 := fun x0 x1 x2 => ((e105 x0 x2 x1) : (op (d1 (op x0 x1) x0) (op x2 (d1 x0 (d2 x0 x0)))) = x1)
  have e109 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 (d1 x0 (d2 x0 x0))))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 (d1 x0 (d2 x0 x0)))))) (e21 x1 x0).symm) : (op x0 (op x1 (op x2 (d1 x0 (d2 x0 x0))))) = (op x0 (op (d1 (i1 x1 x0) x0) (op x2 (d1 x0 (d2 x0 x0)))))).trans ((e104 x0 (i1 x1 x0) x2) : (op x0 (op (d1 (i1 x1 x0) x0) (op x2 (d1 x0 (d2 x0 x0))))) = (i1 x1 x0)))
  have e116 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (d2 x1 x1))) = (d2 x2 (d1 (op x1 x2) x1)) := fun x0 x1 x2 => (((e44 (d1 (op x1 x2) x1) (op x0 (d1 x1 (d2 x1 x1)))).symm : (op x0 (d1 x1 (d2 x1 x1))) = (d2 (op (d1 (op x1 x2) x1) (op x0 (d1 x1 (d2 x1 x1)))) (d1 (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x2) x1))) (e106 x1 x2 x0)) : (d2 (op (d1 (op x1 x2) x1) (op x0 (d1 x1 (d2 x1 x1)))) (d1 (op x1 x2) x1)) = (d2 x2 (d1 (op x1 x2) x1))))
  have e193 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d1 x2 (d2 x2 x2)))) = (d2 (i1 x0 x2) x2) := fun x0 x1 x2 => (((e44 x2 (op x0 (op x1 (d1 x2 (d2 x2 x2))))).symm : (op x0 (op x1 (d1 x2 (d2 x2 x2)))) = (d2 (op x2 (op x0 (op x1 (d1 x2 (d2 x2 x2))))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e109 x2 x0 x1)) : (d2 (op x2 (op x0 (op x1 (d1 x2 (d2 x2 x2))))) x2) = (d2 (i1 x0 x2) x2)))
  have e215 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x0 x0)) = (d2 (d2 x1 (d1 (op x0 x1) x0)) x2) := fun x0 x1 x2 => (((e44 x2 (d1 x0 (d2 x0 x0))).symm : (d1 x0 (d2 x0 x0)) = (d2 (op x2 (d1 x0 (d2 x0 x0))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e116 x2 x0 x1)) : (d2 (op x2 (d1 x0 (d2 x0 x0))) x2) = (d2 (d2 x1 (d1 (op x0 x1) x0)) x2)))
  have e426 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x0 x0)) = (op x1 (d1 x2 (d2 x2 x2))) := fun x0 x1 x2 => (((e215 x0 x0 (d1 (op x2 (d2 x0 (d1 (op x0 x0) x0))) x2)) : (d1 x0 (d2 x0 x0)) = (d2 (d2 x0 (d1 (op x0 x0) x0)) (d1 (op x2 (d2 x0 (d1 (op x0 x0) x0))) x2))).trans ((e116 x1 x2 (d2 x0 (d1 (op x0 x0) x0))).symm : (d2 (d2 x0 (d1 (op x0 x0) x0)) (d1 (op x2 (d2 x0 (d1 (op x0 x0) x0))) x2)) = (op x1 (d1 x2 (d2 x2 x2)))))
  have e496 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x0 x0)) = (d2 (i1 x1 x2) x2) := fun x0 x1 x2 => ((((e426 x0 x1 x0) : (d1 x0 (d2 x0 x0)) = (op x1 (d1 x0 (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e426 x0 x0 x2)) : (op x1 (d1 x0 (d2 x0 x0))) = (op x1 (op x0 (d1 x2 (d2 x2 x2)))))).trans ((e193 x1 x0 x2) : (op x1 (op x0 (d1 x2 (d2 x2 x2)))) = (d2 (i1 x1 x2) x2)))
  have e497 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d1 x2 (d2 x2 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e20 x0 x1).symm) : (d2 x0 x1) = (d2 (i1 (d1 x0 x1) x1) x1)).trans ((e496 x2 (d1 x0 x1) x1).symm : (d2 (i1 (d1 x0 x1) x1) x1) = (d1 x2 (d2 x2 x2))))
  have e527 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (d2 x1 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e497 x2 x0 x1).symm) : (op x0 (d1 x1 (d2 x1 x1))) = (op x0 (d2 x2 x0))).trans ((e43 x0 x2) : (op x0 (d2 x2 x0)) = x2))
  intro ua ub
  exact (e527 ua ua ua).symm.trans (e527 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op x1 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

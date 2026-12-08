import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) (op x1 (op x1 x0))) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x0)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 c910)) (op c910 (op c910 c900))) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 c910)) (op c910 h)) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c900 c910)) (op c910 (op c910 c900))) c910) (op c910 c910)) = (op (op (op (op c910 (op c900 c910)) (op c910 (op c910 c901))) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 (op c900 c910)) (op c910 (op c910 c901))) c910) (op c910 c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x0)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
  have e5 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x1 x0)) (op x0 (op x0 (op x3 (op x0 x0))))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x1 x0)) (op x0 (op x0 h))) x0), (e4 x0 x1 h)⟩) (op (op (op x0 (op x1 x0)) (op x0 (op x0 (op x3 (op x0 x0))))) x0) x3 (e4 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 x1)) (op x1 (op x1 x0))) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x1)) (op x1 (op x1 x0))) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x0 x1)) (op x1 (op x1 x0))) x1) (op x1 x1))).trans ((e4 x1 x0 x0) : (op (op (op (op x1 (op x0 x1)) (op x1 (op x1 x0))) x1) (op x1 x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e10 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op (op x0 (op x1 x1)) x1)) (op x1 (op x1 (op x0 (op x1 x1))))) x1)).trans ((e9 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 (op (op x0 (op x1 x1)) x1)) (op x1 (op x1 (op x0 (op x1 x1))))) x1) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x0)) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (op (op (op x0 (op x1 x0)) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x1)) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e16 x0 x1)) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (op (op (op (op x1 (op x0 x1)) (op x1 (op x1 x0))) x1) (op x1 x1))).trans ((e4 x1 x0 x0) : (op (op (op (op x1 (op x0 x1)) (op x1 (op x1 x0))) x1) (op x1 x1)) = x0))
  have e30 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e34 : ∀ (x1 x2 : M), (op (d2 (op x2 (op x1 x1)) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e18 h x1)⟩) (op (d2 (op x2 (op x1 x1)) x1) x1) x2 (e18 (op x2 (op x1 x1)) x1)
  have e35 : ∀ (x0 x1 : M), (op (d2 (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => ((e34 x1 x0) : (op (d2 (op x0 (op x1 x1)) x1) x1) = x0)
  obtain ⟨d3, e41⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e42 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e41 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e56 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e42 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e13 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e60 : ∀ (x0 x1 : M), (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (op x0 (op x1 x1)) x1))) (e35 x0 x1).symm) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1))).trans ((e6 (d2 (op x0 (op x1 x1)) x1) x1) : (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e83 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e30 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e13 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  obtain ⟨d4, e118⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (d2 (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e120 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e118 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d2 (op x0 (op x1 x1)) x1))).trans ((e60 x0 x1) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e127 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e120 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i1 x1 (d4 x0 x1)))).trans ((e5 (d4 x0 x1) x1) : (op (d4 x0 x1) (i1 x1 (d4 x0 x1))) = x1))
  have e158 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e83 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e83 (d1 x3 x2) x1 x2)
  obtain ⟨d5, e159⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e161 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e159 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e83 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e162 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e159 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e158 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e167 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e161 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d5 x0 x1) x1) (op x1 x1))).trans ((e12 (d5 x0 x1) x1) : (op (d1 (d5 x0 x1) x1) (op x1 x1)) = (d5 x0 x1)))
  have e178 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e56 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d1 (d3 x0 x1) x1) x1)).trans ((e162 (d3 x0 x1) x1) : (d5 (d1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e2711 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x0)) (op x0 (op x0 (d5 x2 x0)))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x0)) (op x0 (op x0 h))) x0)) (e167 x2 x0).symm) : (op (op (op x0 (op x1 x0)) (op x0 (op x0 (d5 x2 x0)))) x0) = (op (op (op x0 (op x1 x0)) (op x0 (op x0 (op x2 (op x0 x0))))) x0)).trans ((e14 x0 x1 x2) : (op (op (op x0 (op x1 x0)) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2))
  have e2712 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x0)) (op x0 (op x0 (d5 (op x3 x0) x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 x0)) (op x0 (op x0 (d5 h x0)))), (e2711 x0 x1 h)⟩) (op (op x0 (op x1 x0)) (op x0 (op x0 (d5 (op x3 x0) x0)))) x3 (e2711 x0 x1 (op x3 x0))
  have e2713 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x0 (op x0 (d3 x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) (op x0 (op x0 h)))) (e178 x2 x0).symm) : (op (op x0 (op x1 x0)) (op x0 (op x0 (d3 x2 x0)))) = (op (op x0 (op x1 x0)) (op x0 (op x0 (d5 (op x2 x0) x0))))).trans ((e2712 x0 x1 x2) : (op (op x0 (op x1 x0)) (op x0 (op x0 (d5 (op x2 x0) x0)))) = x2))
  have e2757 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (op x0 (d3 x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (op x0 (d3 x2 x0))))) (e127 x0 x1).symm) : (op (op x0 x1) (op x0 (op x0 (d3 x2 x0)))) = (op (op x0 (op (d4 x0 x1) x0)) (op x0 (op x0 (d3 x2 x0))))).trans ((e2713 x0 (d4 x0 x1) x2) : (op (op x0 (op (d4 x0 x1) x0)) (op x0 (op x0 (d3 x2 x0)))) = x2))
  have e2979 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x1 (d3 x2 x1)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 (d3 x2 x1))))) (e5 x1 x0).symm) : (op x0 (op x1 (op x1 (d3 x2 x1)))) = (op (op x1 (i1 x0 x1)) (op x1 (op x1 (d3 x2 x1))))).trans ((e2757 x1 (i1 x0 x1) x2) : (op (op x1 (i1 x0 x1)) (op x1 (op x1 (d3 x2 x1)))) = x2))
  have e3072 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e127 (op x0 (op x0 (d3 x1 x0))) x0).symm : x0 = (op (d4 (op x0 (op x0 (d3 x1 x0))) x0) (op x0 (op x0 (d3 x1 x0))))).trans ((e2979 (d4 (op x0 (op x0 (d3 x1 x0))) x0) x0 x1) : (op (d4 (op x0 (op x0 (d3 x1 x0))) x0) (op x0 (op x0 (d3 x1 x0)))) = x1))
  intro ua ub
  exact (e3072 ua ua).symm.trans (e3072 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

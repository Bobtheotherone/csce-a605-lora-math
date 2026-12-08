import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x1 x0)))) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x1 x0)))) (op x1 x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 (op x0 x2)))) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 (op x0 x2)))) (op x0 x2)) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 (op c910 (op c900 (op c910 c900)))) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 (op c900 h))) (op c910 c900)) (op c910 c910))) s2_4) : (op (op (op c910 (op c910 (op c900 (op c910 c900)))) (op c910 c900)) (op c910 c910)) = (op (op (op c910 (op c910 (op c900 (op c910 c901)))) (op c910 c900)) (op c910 c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 (op c900 (op c910 c901)))) h) (op c910 c910))) s2_4) : (op (op (op c910 (op c910 (op c900 (op c910 c901)))) (op c910 c900)) (op c910 c910)) = (op (op (op c910 (op c910 (op c900 (op c910 c901)))) (op c910 c901)) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 (op c910 (op c900 (op c910 c901)))) (op c910 c901)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 (op x0 x2)))) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 (op x0 x2)))) (op x0 x2)) (op x0 x0)) = x2)
  have e5 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 (op x1 (op x0 (op x3 (op x0 x0)))))) (op x0 (op x3 (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op x0 (op x1 (op x0 h)))) (op x0 h)), (e4 x0 x1 h)⟩) (op (op x0 (op x0 (op x1 (op x0 (op x3 (op x0 x0)))))) (op x0 (op x3 (op x0 x0)))) x3 (e4 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x1 (op x0 (op x1 x0)))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 (op x1 x0)))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op x1 (op x1 (op x0 (op x1 x0)))) (op x1 x0)) (op x1 x1))).trans ((e4 x1 x0 x0) : (op (op (op x1 (op x1 (op x0 (op x1 x0)))) (op x1 x0)) (op x1 x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e10 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op x1 (op x0 (op x1 x1)))))) (op x1 (op x0 (op x1 x1))))).trans ((e9 x1 (op x0 (op x1 x1)) x0) : (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op x1 (op x0 (op x1 x1)))))) (op x1 (op x0 (op x1 x1)))) = x0))
  have e17 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x1)) (op x0 x0)) (op x0 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) (op x0 x0)) (op x0 x0))) (e4 x0 x0 x1).symm) : (op (op (op x0 (op x0 x1)) (op x0 x0)) (op x0 x0)) = (op (op (op x0 (op x0 (op (op (op x0 (op x0 (op x0 (op x0 x1)))) (op x0 x1)) (op x0 x0)))) (op x0 x0)) (op x0 x0))).trans ((e4 x0 (op (op x0 (op x0 (op x0 (op x0 x1)))) (op x0 x1)) x0) : (op (op (op x0 (op x0 (op (op (op x0 (op x0 (op x0 (op x0 x1)))) (op x0 x1)) (op x0 x0)))) (op x0 x0)) (op x0 x0)) = x0))
  have e19 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e30 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e19 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e13 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e43 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e30 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e30 (d1 x3 x2) x1 x2)
  obtain ⟨d2, e44⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e44 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e30 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e47 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e44 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e43 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e51 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e46 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0 x1) x1) (op x1 x1))).trans ((e12 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e103 : ∀ (x0 x1 : M), (d2 (d2 (op x0 (op x0 x1)) x0) x0) = x0 := fun x0 x1 => ((((e51 (d2 (op x0 (op x0 x1)) x0) x0).symm : (d2 (d2 (op x0 (op x0 x1)) x0) x0) = (op (d2 (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e51 (op x0 (op x0 x1)) x0).symm) : (op (d2 (op x0 (op x0 x1)) x0) (op x0 x0)) = (op (op (op x0 (op x0 x1)) (op x0 x0)) (op x0 x0)))).trans ((e17 x0 x1) : (op (op (op x0 (op x0 x1)) (op x0 x0)) (op x0 x0)) = x0))
  have e104 : ∀ (x0 x1 : M), (d2 (d2 (op x0 x1) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d2 (op x0 h) x0) x0)) (e5 x0 x1).symm) : (d2 (d2 (op x0 x1) x0) x0) = (d2 (d2 (op x0 (op x0 (i1 x1 x0))) x0) x0)).trans ((e103 x0 (i1 x1 x0)) : (d2 (d2 (op x0 (op x0 (i1 x1 x0))) x0) x0) = x0))
  have e112 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d2 h x1) x1)) (e5 x1 x0).symm) : (d2 (d2 x0 x1) x1) = (d2 (d2 (op x1 (i1 x0 x1)) x1) x1)).trans ((e104 x1 (i1 x0 x1)) : (d2 (d2 (op x1 (i1 x0 x1)) x1) x1) = x1))
  have e121 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e47 x0 x1).symm) : (d2 x0 x1) = (d2 (d2 (d1 x0 x1) x1) x1)).trans ((e112 (d1 x0 x1) x1) : (d2 (d2 (d1 x0 x1) x1) x1) = x1))
  have e124 : ∀ (x0 x1 : M), (d1 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e121 x1 x0).symm) : (d1 x0 x0) = (d1 (d2 x1 x0) x0)).trans ((e46 x1 x0) : (d1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e124 ua ua).symm.trans (e124 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x1 x0)))) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

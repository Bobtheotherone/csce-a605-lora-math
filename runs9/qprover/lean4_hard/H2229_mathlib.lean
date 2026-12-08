import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x0)) (op x0 x1)) (op x2 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x0)) (op x0 x1)) (op x2 x2)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) (op x2 x2)) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 c900) (op c900 c900)) (op c900 c900)) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) h) (op c900 c900)) (op c900 c900))) s2_4) : (op (op (op (op c900 c900) (op c900 c900)) (op c900 c900)) (op c900 c900)) = (op (op (op (op c900 c900) (op c901 c901)) (op c900 c900)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op (op h (op c901 c901)) (op c900 c900)) (op c900 c900))) s2_4) : (op (op (op (op c900 c900) (op c901 c901)) (op c900 c900)) (op c900 c900)) = (op (op (op (op c901 c901) (op c901 c901)) (op c900 c900)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op (op (op c901 c901) (op c901 c901)) h) (op c900 c900))) s2_4) : (op (op (op (op c901 c901) (op c901 c901)) (op c900 c900)) (op c900 c900)) = (op (op (op (op c901 c901) (op c901 c901)) (op c901 c901)) (op c900 c900)))).trans ((s2_3 c901 c901 c900) : (op (op (op (op c901 c901) (op c901 c901)) (op c901 c901)) (op c900 c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) (op x2 x2)) = x1)
  have e9 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e10 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  obtain ⟨d1, e17⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e18 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e17 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e24 : ∀ (x0 : M), (op x0 (i1 x0)) = (d1 (i1 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h (i1 x0))) (e9 x0).symm) : (op x0 (i1 x0)) = (op (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e18 (i1 x0)) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = (d1 (i1 x0))))
  have e32 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) (op x0 (op x3 (op x2 x2)))) (op (op x3 (op x2 x2)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x2 x2))) (fun (h : M) => ⟨(op (op (op x0 x0) (op x0 h)) (op h x0)), (e8 x0 h x2)⟩) (op (op (op x0 x0) (op x0 (op x3 (op x2 x2)))) (op (op x3 (op x2 x2)) x0)) x3 (e8 x0 (op x3 (op x2 x2)) x2)
  obtain ⟨d2, e33⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) := ⟨fun x0 => (op (op (op x0 x0) (op x0 x0)) (op x0 x0)), fun x0 => rfl⟩
  have e34 : ∀ (x0 : M), (d1 (op x0 x0)) = (d2 x0) := fun x0 => (((e18 (op x0 x0)).symm : (d1 (op x0 x0)) = (op (op (op x0 x0) (op x0 x0)) (op x0 x0))).trans ((e33 x0).symm : (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (d2 x0)))
  have e35 : ∀ (x0 x1 : M), (op (d2 x0) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e33 x0)) : (op (d2 x0) (op x1 x1)) = (op (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) (op x1 x1))).trans ((e8 x0 x0 x1) : (op (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) (op x1 x1)) = x0))
  have e36 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1))) = x0 := fun x0 x1 => (((e33 (op x0 (op x1 x1))) : (d2 (op x0 (op x1 x1))) = (op (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))) (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))).trans ((e32 (op x0 (op x1 x1)) x1 x0) : (op (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))) (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))) = x0))
  have e51 : ∀ (x0 x1 : M), (op (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0) h)) (e9 x1).symm) : (op (d2 x0) x1) = (op (d2 x0) (op (i1 x1) (i1 x1)))).trans ((e35 x0 (i1 x1)) : (op (d2 x0) (op (i1 x1) (i1 x1))) = x0))
  have e55 : ∀ (x1 x2 : M), (op (d2 x2) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(op h (op x1 x1)), (e36 h x1)⟩) (op (d2 x2) (op x1 x1)) x2 (e36 (d2 x2) x1)
  obtain ⟨d3, e56⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e58 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e56 x0)) : (d2 (d3 x0)) = (d2 (op x0 (op x0 x0)))).trans ((e36 x0 x0) : (d2 (op x0 (op x0 x0))) = x0))
  have e59 : ∀ (x0 : M), (d3 (d2 x0)) = x0 := fun x0 => (((e56 (d2 x0)) : (d3 (d2 x0)) = (op (d2 x0) (op (d2 x0) (d2 x0)))).trans ((e55 (d2 x0) x0) : (op (d2 x0) (op (d2 x0) (d2 x0))) = x0))
  have e63 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) = (d2 x1) := fun x0 x1 => (((e36 (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) x0).symm : (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) = (d2 (op (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d2 h)) (e8 x0 x1 x0)) : (d2 (op (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) (op x0 x0))) = (d2 x1)))
  have e77 : ∀ (x0 : M), (i1 x0) = (d2 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e51 x0 (d2 x0)).symm) : (i1 x0) = (i1 (op (d2 x0) (d2 x0)))).trans ((e10 (d2 x0)) : (i1 (op (d2 x0) (d2 x0))) = (d2 x0)))
  have e79 : ∀ (x0 : M), (d1 (i1 (d2 x0))) = x0 := fun x0 => (((e24 (d2 x0)).symm : (d1 (i1 (d2 x0))) = (op (d2 x0) (i1 (d2 x0)))).trans ((e51 x0 (i1 (d2 x0))) : (op (d2 x0) (i1 (d2 x0))) = x0))
  have e84 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e58 x0).symm) : (op x0 x1) = (op (d2 (d3 x0)) x1)).trans ((e51 (d3 x0) x1) : (op (d2 (d3 x0)) x1) = (d3 x0)))
  have e85 : ∀ (x0 : M), (d2 (d2 x0)) = (d1 x0) := fun x0 => (((e34 (d2 x0)).symm : (d2 (d2 x0)) = (d1 (op (d2 x0) (d2 x0)))).trans ((congrArg (fun (h : M) => (d1 h)) (e51 x0 (d2 x0))) : (d1 (op (d2 x0) (d2 x0))) = (d1 x0)))
  have e94 : ∀ (x0 : M), (d1 (d2 (d2 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e77 (d2 x0)).symm) : (d1 (d2 (d2 x0))) = (d1 (i1 (d2 x0)))).trans ((e79 x0) : (d1 (i1 (d2 x0))) = x0))
  have e101 : ∀ (x0 : M), (d1 (d2 x0)) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 (d2 h))) (e58 x0).symm) : (d1 (d2 x0)) = (d1 (d2 (d2 (d3 x0))))).trans ((e94 (d3 x0)) : (d1 (d2 (d2 (d3 x0)))) = (d3 x0)))
  have e109 : ∀ (x0 : M), (d3 (d1 x0)) = (d2 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e85 x0).symm) : (d3 (d1 x0)) = (d3 (d2 (d2 x0)))).trans ((e59 (d2 x0)) : (d3 (d2 (d2 x0))) = (d2 x0)))
  have e117 : ∀ (x0 : M), (d3 (d3 x0)) = (d1 x0) := fun x0 => (((e101 (d3 x0)).symm : (d3 (d3 x0)) = (d1 (d2 (d3 x0)))).trans ((congrArg (fun (h : M) => (d1 h)) (e58 x0)) : (d1 (d2 (d3 x0))) = (d1 x0)))
  have e121 : ∀ (x0 x1 : M), (d2 x0) = (d2 x1) := fun x0 x1 => (((((((((e109 x0).symm : (d2 x0) = (d3 (d1 x0))).trans ((e84 (d1 x0) (d3 x1)).symm : (d3 (d1 x0)) = (op (d1 x0) (d3 x1)))).trans ((congrArg (fun (h : M) => (op (d1 x0) h)) (e84 x1 x0).symm) : (op (d1 x0) (d3 x1)) = (op (d1 x0) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op h (op x1 x0))) (e117 x0).symm) : (op (d1 x0) (op x1 x0)) = (op (d3 (d3 x0)) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op h (op x1 x0))) (e84 (d3 x0) (d3 x0)).symm) : (op (d3 (d3 x0)) (op x1 x0)) = (op (op (d3 x0) (d3 x0)) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op (op (d3 x0) h) (op x1 x0))) (e84 x0 x1).symm) : (op (op (d3 x0) (d3 x0)) (op x1 x0)) = (op (op (d3 x0) (op x0 x1)) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op (op h (op x0 x1)) (op x1 x0))) (e84 x0 x0).symm) : (op (op (d3 x0) (op x0 x1)) (op x1 x0)) = (op (op (op x0 x0) (op x0 x1)) (op x1 x0)))).trans ((e63 x0 x1) : (op (op (op x0 x0) (op x0 x1)) (op x1 x0)) = (d2 x1)))
  have e122 : ∀ (x0 x1 : M), (d2 x0) = x1 := fun x0 x1 => (((e121 (d3 x1) x0).symm : (d2 x0) = (d2 (d3 x1))).trans ((e58 x1) : (d2 (d3 x1)) = x1))
  intro ua ub
  exact (e122 ua ua).symm.trans (e122 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x0)) (op x0 x1)) (op x2 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x1 x1)))) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x1 x1)))) (op x1 x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 x2)) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 (op c910 (op c900 (op c910 c910)))) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 (op c900 (op c910 c910)))) h) (op c910 c910))) s2_4) : (op (op (op c910 (op c910 (op c900 (op c910 c910)))) (op c910 c900)) (op c910 c910)) = (op (op (op c910 (op c910 (op c900 (op c910 c910)))) (op c910 c901)) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 (op c910 (op c900 (op c910 c910)))) (op c910 c901)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 x2)) (op x0 x0)) = x2)
  have e5 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 (op x3 (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 h)), (e4 x0 x1 h)⟩) (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 (op x3 (op x0 x0)))) x3 (e4 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x1 (op x0 (op x1 x1)))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 (op x1 x1)))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op x1 (op x1 (op x0 (op x1 x1)))) (op x1 x0)) (op x1 x1))).trans ((e4 x1 x0 x0) : (op (op (op x1 (op x1 (op x0 (op x1 x1)))) (op x1 x0)) (op x1 x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e10 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op x1 x1)))) (op x1 (op x0 (op x1 x1))))).trans ((e9 x1 (op x0 (op x1 x1)) x0) : (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op x1 x1)))) (op x1 (op x0 (op x1 x1)))) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 (op x2 (op x0 x0)))) = x2 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 (op x2 (op x0 x0)))) = x2)
  have e21 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e31 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e21 x1 x2).symm) : (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = (op (d1 x0 x1) (op x1 x1))).trans ((e12 x0 x1) : (op (d1 x0 x1) (op x1 x1)) = x0))
  have e33 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e21 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e13 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e50 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e33 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e33 (d1 x3 x2) x1 x2)
  obtain ⟨d2, e51⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e53 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e51 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e33 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e54 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e51 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e50 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e58 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e53 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0 x1) x1) (op x1 x1))).trans ((e12 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e61 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (d1 x1 x2))) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (d1 x1 x2)))) (e53 x0 x2).symm) : (op x0 (i1 x1 (d1 x1 x2))) = (op (d1 (d2 x0 x2) x2) (i1 x1 (d1 x1 x2)))).trans ((e31 (d2 x0 x2) x2 x1) : (op (d1 (d2 x0 x2) x2) (i1 x1 (d1 x1 x2))) = (d2 x0 x2)))
  have e99 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (d2 x1 x0))) (op x0 (d2 x2 x0))) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 (op x0 (d2 x1 x0))) (op x0 h))) (e58 x2 x0).symm) : (op (op x0 (op x0 (d2 x1 x0))) (op x0 (d2 x2 x0))) = (op (op x0 (op x0 (d2 x1 x0))) (op x0 (op x2 (op x0 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 h)) (op x0 (op x2 (op x0 x0))))) (e58 x1 x0).symm) : (op (op x0 (op x0 (d2 x1 x0))) (op x0 (op x2 (op x0 x0)))) = (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 (op x2 (op x0 x0)))))).trans ((e14 x0 x1 x2) : (op (op x0 (op x0 (op x1 (op x0 x0)))) (op x0 (op x2 (op x0 x0)))) = x2))
  have e100 : ∀ (x0 x1 x3 : M), (op x0 (d2 (op (op x0 (op x0 (d2 x1 x0))) x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 (op x0 (d2 x1 x0))) h)) (fun (h : M) => ⟨(op x0 (d2 h x0)), (e99 x0 x1 h)⟩) (op x0 (d2 (op (op x0 (op x0 (d2 x1 x0))) x3) x0)) x3 (e99 x0 x1 (op (op x0 (op x0 (d2 x1 x0))) x3))
  have e101 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op (op x0 (op x0 (d2 x1 x0))) x2) x0)) = x2 := fun x0 x1 x2 => ((e100 x0 x1 x2) : (op x0 (d2 (op (op x0 (op x0 (d2 x1 x0))) x2) x0)) = x2)
  have e121 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d2 x2 x0)))) (e101 x0 x0 x1).symm) : (op (op x0 x1) (op x0 (d2 x2 x0))) = (op (op x0 (op x0 (d2 (op (op x0 (op x0 (d2 x0 x0))) x1) x0))) (op x0 (d2 x2 x0)))).trans ((e99 x0 (op (op x0 (op x0 (d2 x0 x0))) x1) x2) : (op (op x0 (op x0 (d2 (op (op x0 (op x0 (d2 x0 x0))) x1) x0))) (op x0 (d2 x2 x0))) = x2))
  have e183 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d2 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (d2 x2 x1)))) (e5 x1 x0).symm) : (op x0 (op x1 (d2 x2 x1))) = (op (op x1 (i1 x0 x1)) (op x1 (d2 x2 x1)))).trans ((e121 x1 (i1 x0 x1) x2) : (op (op x1 (i1 x0 x1)) (op x1 (d2 x2 x1))) = x2))
  have e208 : ∀ (x0 x1 x3 : M), (d2 (op x0 (op x1 x3)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x1 h))) (fun (h : M) => ⟨(d2 h x1), (e183 x0 x1 h)⟩) (d2 (op x0 (op x1 x3)) x1) x3 (e183 x0 x1 (op x0 (op x1 x3)))
  have e209 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => ((e208 x0 x1 x2) : (d2 (op x0 (op x1 x2)) x1) = x2)
  have e245 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e61 x0 x0 x1).symm) : (d2 (d2 x0 x1) x1) = (d2 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d2 (op x0 h) x1)) (e21 x1 x0).symm) : (d2 (op x0 (i1 x0 (d1 x0 x1))) x1) = (d2 (op x0 (op x1 x1)) x1))).trans ((e209 x0 x1 x1) : (d2 (op x0 (op x1 x1)) x1) = x1))
  have e292 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e54 x0 x1).symm) : (d2 x0 x1) = (d2 (d2 (d1 x0 x1) x1) x1)).trans ((e245 (d1 x0 x1) x1) : (d2 (d2 (d1 x0 x1) x1) x1) = x1))
  have e301 : ∀ (x0 x1 : M), (d1 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e292 x1 x0).symm) : (d1 x0 x0) = (d1 (d2 x1 x0) x0)).trans ((e53 x1 x0) : (d1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e301 ua ua).symm.trans (e301 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 (op x1 x1)))) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

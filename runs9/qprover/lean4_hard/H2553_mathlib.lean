import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 x1) x0) (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 x1) x0) (op x2 x0)) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 x0) x1) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op (op x1 x0) x1) (op x2 x1)) x0))) = x1)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_5 : ∀ (x0 : M), (op c910 (op c910 (op (op (op (op c901 c910) c901) (op x0 c900)) c910))) = c900 := fun x0 => (((congrArg (fun (h : M) => (op c910 (op c910 (op (op h (op x0 c900)) c910)))) s2_4.symm) : (op c910 (op c910 (op (op (op (op c901 c910) c901) (op x0 c900)) c910))) = (op c910 (op c910 (op (op (op (op c900 c910) c900) (op x0 c900)) c910)))).trans ((s2_3 c910 c900 x0) : (op c910 (op c910 (op (op (op (op c900 c910) c900) (op x0 c900)) c910))) = c900))
    have s2_8 : c900 = c901 := ((((s2_5 (op c900 c910)).symm : c900 = (op c910 (op c910 (op (op (op (op c901 c910) c901) (op (op c900 c910) c900)) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op (op (op (op c901 c910) c901) h) c910)))) s2_4) : (op c910 (op c910 (op (op (op (op c901 c910) c901) (op (op c900 c910) c900)) c910))) = (op c910 (op c910 (op (op (op (op c901 c910) c901) (op (op c901 c910) c901)) c910))))).trans ((s2_3 c910 c901 (op c901 c910)) : (op c910 (op c910 (op (op (op (op c901 c910) c901) (op (op c901 c910) c901)) c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 x0) x1) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op (op x1 x0) x1) (op x2 x1)) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s6_12 : (op (op c900 c900) c910) = (op (op c901 c901) c910) := (hyp : (op (op c900 c900) c910) = (op (op c901 c901) c910))
    have s6_23 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 (i1 x1 x0))) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op h (op x2 (i1 x1 x0))) x0)))) (s6_8 x1 x0).symm) : (op x0 (op x0 (op (op x1 (op x2 (i1 x1 x0))) x0))) = (op x0 (op x0 (op (op (op (op (i1 x1 x0) x0) (i1 x1 x0)) (op x2 (i1 x1 x0))) x0)))).trans ((s6_7 x0 (i1 x1 x0) x2) : (op x0 (op x0 (op (op (op (op (i1 x1 x0) x0) (i1 x1 x0)) (op x2 (i1 x1 x0))) x0))) = (i1 x1 x0)))
    have s6_30 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op x1 x1) x0))) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 h) x0)))) (s6_8 x1 x0).symm) : (op x0 (op x0 (op (op x1 x1) x0))) = (op x0 (op x0 (op (op x1 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x0)))).trans ((s6_23 x0 x1 (op (i1 x1 x0) x0)) : (op x0 (op x0 (op (op x1 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x0))) = (i1 x1 x0)))
    have s6_33 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_30 c910 c900).symm : (i1 c900 c910) = (op c910 (op c910 (op (op c900 c900) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s6_12) : (op c910 (op c910 (op (op c900 c900) c910))) = (op c910 (op c910 (op (op c901 c901) c910))))).trans ((s6_30 c910 c901) : (op c910 (op c910 (op (op c901 c901) c910))) = (i1 c901 c910)))
    have s6_38 : c900 = c901 := (((((s6_8 c900 c910).symm : c900 = (op (op (i1 c900 c910) c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (i1 c900 c910))) s6_33) : (op (op (i1 c900 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) c910) h)) s6_33) : (op (op (i1 c901 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c901 c910)))).trans ((s6_8 c901 c910) : (op (op (i1 c901 c910) c910) (i1 c901 c910)) = c901))
    exact (s6_38 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x0 x0) x1) x1) x0 (e6 x1 (op (op x0 x0) x1))
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 x0) x1) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op (op x1 x0) x1) (op x2 x1)) x0))) = x1)
  have e11 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e16 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op x0 x0) x1) x1) = x0)
  obtain ⟨d1, e70⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 x1) x0) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op (op x0 x1) x0) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e71 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x2 x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e70 x0 x1 x2).symm : (op (op (op x0 x1) x0) (op x2 x0)) = (d1 x0 x1 x2))
  have e89 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x1 x2) = (op x0 (op x2 (i1 x0 x1))) := fun x0 x1 x2 => (((e71 (i1 x0 x1) x1 x2).symm : (d1 (i1 x0 x1) x1 x2) = (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) (op x2 (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (op h (op x2 (i1 x0 x1)))) (e11 x0 x1)) : (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) (op x2 (i1 x0 x1))) = (op x0 (op x2 (i1 x0 x1)))))
  have e111 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1 (op (i1 x0 x1) x1)) = (op x0 x0) := fun x0 x1 => (((e89 x0 x1 (op (i1 x0 x1) x1)) : (d1 (i1 x0 x1) x1 (op (i1 x0 x1) x1)) = (op x0 (op (op (i1 x0 x1) x1) (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e11 x0 x1)) : (op x0 (op (op (i1 x0 x1) x1) (i1 x0 x1))) = (op x0 x0)))
  have e182 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x0 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e71 x1 x0 x2).symm) : (op x0 (op x0 (op (d1 x1 x0 x2) x0))) = (op x0 (op x0 (op (op (op (op x1 x0) x1) (op x2 x1)) x0)))).trans ((e10 x0 x1 x2) : (op x0 (op x0 (op (op (op (op x1 x0) x1) (op x2 x1)) x0))) = x1))
  have e183 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x0 x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x0 x2) x0)), (e182 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x0 x2) x0)) x3 (e182 x0 (op x0 x3) x2)
  obtain ⟨d2, e184⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x1 x0) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x1 x0) x1)), fun x0 x1 => rfl⟩
  have e187 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e184 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) x0 (op x0 x1)) x0))).trans ((e183 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) x0 (op x0 x1)) x0)) = x1))
  have e195 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 x0))) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x0 x2), (e182 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 x0))) x0 x2) x3 (e182 x0 (op x0 (op x0 (op x3 x0))) x2)
  have e196 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 x0))) x0 x2) = x1 := fun x0 x1 x2 => ((e195 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 x0))) x0 x2) = x1)
  have e403 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e182 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (op (d1 x0 x1 x3) x1))) x1 x2)).trans ((e196 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (op (d1 x0 x1 x3) x1))) x1 x2) = (d1 x0 x1 x3)))
  have e486 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (i1 x0 x1) x1 x2) := fun x0 x1 x2 => (((e111 x0 x1).symm : (op x0 x0) = (d1 (i1 x0 x1) x1 (op (i1 x0 x1) x1))).trans ((e403 (i1 x0 x1) x1 (op (i1 x0 x1) x1) x2) : (d1 (i1 x0 x1) x1 (op (i1 x0 x1) x1)) = (d1 (i1 x0 x1) x1 x2)))
  have e576 : ∀ (x0 x1 x2 : M), (d2 (d1 (i1 x0 x1) x1 x2) x0) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e486 x0 x1 x2).symm) : (d2 (d1 (i1 x0 x1) x1 x2) x0) = (d2 (op x0 x0) x0)).trans ((e187 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e593 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 x2)) = x1 := fun x0 x1 x2 => ((((e187 x1 (op x0 (i1 x1 x2))).symm : (op x0 (i1 x1 x2)) = (d2 (op x1 (op x0 (i1 x1 x2))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e89 x1 x2 x0).symm) : (d2 (op x1 (op x0 (i1 x1 x2))) x1) = (d2 (d1 (i1 x1 x2) x2 x0) x1))).trans ((e576 x1 x2 x0) : (d2 (d1 (i1 x1 x2) x2 x0) x1) = x1))
  have e604 : ∀ (x0 x1 x2 : M), (i3 x0 (i1 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 x0 x1))) (e593 (op x2 x2) x0 x1).symm) : (i3 x0 (i1 x0 x1)) = (i3 (op (op x2 x2) (i1 x0 x1)) (i1 x0 x1))).trans ((e16 x2 (i1 x0 x1)) : (i3 (op (op x2 x2) (i1 x0 x1)) (i1 x0 x1)) = x2))
  intro ua ub
  exact (e604 ua ua ua).symm.trans (e604 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 x1) x0) (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

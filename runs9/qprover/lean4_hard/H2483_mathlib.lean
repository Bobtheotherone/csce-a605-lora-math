import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 (op x1 x3)) x1) x1)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 (op x1 x3)) x1) x1)) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 (op x0 x3)) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 (op x0 x3)) x0) x0)) x0)) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_6 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 x3) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op (op x2 h) x0) x0)) x0))) (s2_3 x0 x3 x0 x0).symm) : (op x0 (op (op x1 (op (op (op x2 x3) x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op x2 (op x0 (op (op x3 (op (op (op x0 (op x0 x0)) x0) x0)) x0))) x0) x0)) x0))).trans ((s2_3 x0 x1 x2 (op (op x3 (op (op (op x0 (op x0 x0)) x0) x0)) x0)) : (op x0 (op (op x1 (op (op (op x2 (op x0 (op (op x3 (op (op (op x0 (op x0 x0)) x0) x0)) x0))) x0) x0)) x0)) = x1))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) x0)) x0))) (s2_6 x0 x2 x0 x0).symm) : (op x0 (op (op x1 (op (op x2 x0) x0)) x0)) = (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op (op (op x0 x0) x0) x0)) x0)) x0) x0)) x0))).trans ((s2_6 x0 x1 x0 (op (op x2 (op (op (op x0 x0) x0) x0)) x0)) : (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op (op (op x0 x0) x0) x0)) x0)) x0) x0)) x0)) = x1))
    have s2_8 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op x0 (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op h (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2)))) (s2_7 x2 x0 x1).symm) : (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op x0 (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op (op x2 (op (op x0 (op (op x1 x2) x2)) x2)) (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2)))).trans ((s2_7 (op (op x0 (op (op x1 x2) x2)) x2) x3 x2) : (op (op (op x0 (op (op x1 x2) x2)) x2) (op (op x3 (op (op x2 (op (op x0 (op (op x1 x2) x2)) x2)) (op (op x0 (op (op x1 x2) x2)) x2))) (op (op x0 (op (op x1 x2) x2)) x2))) = x3))
    have s2_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 x0) (op (op x0 (op (op x1 x0) x0)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 h) (op (op x0 (op (op x1 x0) x0)) x0)))) (s2_7 x0 x0 x1).symm) : (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 x0) (op (op x0 (op (op x1 x0) x0)) x0))) = (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 (op x0 (op (op x0 (op (op x1 x0) x0)) x0))) (op (op x0 (op (op x1 x0) x0)) x0)))).trans ((s2_8 x0 x1 x0 x2) : (op (op (op x0 (op (op x1 x0) x0)) x0) (op (op x2 (op x0 (op (op x0 (op (op x1 x0) x0)) x0))) (op (op x0 (op (op x1 x0) x0)) x0))) = x2))
    have s2_10 : c900 = c901 := ((((s2_9 c910 c900 c900).symm : c900 = (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c900 c910) (op (op c910 (op (op c900 c910) c910)) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c900 c910) c910)) c910) (op h (op (op c910 (op (op c900 c910) c910)) c910)))) s2_4) : (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c900 c910) (op (op c910 (op (op c900 c910) c910)) c910))) = (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c901 c910) (op (op c910 (op (op c900 c910) c910)) c910))))).trans ((s2_9 c910 c900 c901) : (op (op (op c910 (op (op c900 c910) c910)) c910) (op (op c901 c910) (op (op c910 (op (op c900 c910) c910)) c910))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 (op x0 x3)) x0) x0)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 (op x0 x3)) x0) x0)) x0)) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x0 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x0 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e24 x1 x0 x2).symm : (op (op x0 (op x1 x2)) x1) = (d1 x1 x0 x2))
  have e33 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 (op x0 x2)) x2) = (op x1 x0) := fun x0 x1 x2 => (((e25 (i1 x1 (op x0 x2)) x0 x2).symm : (d1 x0 (i1 x1 (op x0 x2)) x2) = (op (op (i1 x1 (op x0 x2)) (op x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e9 x1 (op x0 x2))) : (op (op (i1 x1 (op x0 x2)) (op x0 x2)) x0) = (op x1 x0)))
  have e180 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (d1 x0 x2 x3) x0)) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x0)) x0))) (e25 x2 x0 x3).symm) : (op x0 (op (op x1 (op (d1 x0 x2 x3) x0)) x0)) = (op x0 (op (op x1 (op (op (op x2 (op x0 x3)) x0) x0)) x0))).trans ((e8 x0 x1 x2 x3) : (op x0 (op (op x1 (op (op (op x2 (op x0 x3)) x0) x0)) x0)) = x1))
  obtain ⟨d2, e182⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op (d1 x1 x0 x0) x1)) x1) := ⟨fun x0 x1 => (op (op x0 (op (d1 x1 x0 x0) x1)) x1), fun x0 x1 => rfl⟩
  have e184 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e182 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x1 (op (d1 x0 x1 x1) x0)) x0))).trans ((e180 x0 x1 x1 x1) : (op x0 (op (op x1 (op (d1 x0 x1 x1) x0)) x0)) = x1))
  have e187 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x4 x0)) (op (d1 x0 x2 x3) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(op h (op (d1 x0 x2 x3) x0)), (e180 x0 h x2 x3)⟩) (op (op x0 (op x4 x0)) (op (d1 x0 x2 x3) x0)) x4 (e180 x0 (op x0 (op x4 x0)) x2 x3)
  obtain ⟨d3, e188⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (d1 x1 x0 x0) x1)) := ⟨fun x0 x1 => (op x0 (op (d1 x1 x0 x0) x1)), fun x0 x1 => rfl⟩
  have e191 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 x0)) x0) = x1 := fun x0 x1 => (((e188 (op x0 (op x1 x0)) x0) : (d3 (op x0 (op x1 x0)) x0) = (op (op x0 (op x1 x0)) (op (d1 x0 (op x0 (op x1 x0)) (op x0 (op x1 x0))) x0))).trans ((e187 x0 (op x0 (op x1 x0)) (op x0 (op x1 x0)) x1) : (op (op x0 (op x1 x0)) (op (d1 x0 (op x0 (op x1 x0)) (op x0 (op x1 x0))) x0)) = x1))
  have e279 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d1 x1 x2 x3) x1)) = (d3 x0 x1) := fun x0 x1 x2 x3 => (((e191 x1 (op x0 (op (d1 x1 x2 x3) x1))).symm : (op x0 (op (d1 x1 x2 x3) x1)) = (d3 (op x1 (op (op x0 (op (d1 x1 x2 x3) x1)) x1)) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e180 x1 x0 x2 x3)) : (d3 (op x1 (op (op x0 (op (d1 x1 x2 x3) x1)) x1)) x1) = (d3 x0 x1)))
  have e523 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e33 x2 x1 x0).symm) : (op x0 (op (op x1 x2) x2)) = (op x0 (op (d1 x2 (i1 x1 (op x2 x0)) x0) x2))).trans ((e279 x0 x2 (i1 x1 (op x2 x0)) x0) : (op x0 (op (d1 x2 (i1 x1 (op x2 x0)) x0) x2)) = (d3 x0 x2)))
  have e543 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e9 x1 x2).symm) : (op x0 (op x1 x2)) = (op x0 (op (op (i1 x1 x2) x2) x2))).trans ((e523 x0 (i1 x1 x2) x2) : (op x0 (op (op (i1 x1 x2) x2) x2)) = (d3 x0 x2)))
  have e570 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e9 x1 x2).symm) : (op x0 x1) = (op x0 (op (i1 x1 x2) x2))).trans ((e543 x0 (i1 x1 x2) x2) : (op x0 (op (i1 x1 x2) x2)) = (d3 x0 x2)))
  have e601 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((e570 x0 (d2 x2 x0) x1).symm : (d3 x0 x1) = (op x0 (d2 x2 x0))).trans ((e184 x0 x2) : (op x0 (d2 x2 x0)) = x2))
  intro ua ub
  exact (e601 ua ua ua).symm.trans (e601 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 (op x1 x3)) x1) x1)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x3)) x1) (op x0 (op x0 x1))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x3)) x1) (op x0 (op x0 x1))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x2)) x0) (op x3 (op x3 x0))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op x0 x2)) x0) (op x3 (op x3 x0))) x0) = x3)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) (op c910 c900)) c910) (op c900 (op c900 c910))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) (op c910 c900)) c910) h) c910)) s2_4) : (op (op (op (op (op c910 c900) (op c910 c900)) c910) (op c900 (op c900 c910))) c910) = (op (op (op (op (op c910 c900) (op c910 c900)) c910) (op c901 (op c901 c910))) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op (op c910 c900) (op c910 c900)) c910) (op c901 (op c901 c910))) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x2)) x0) (op x3 (op x3 x0))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op x0 x2)) x0) (op x3 (op x3 x0))) x0) = x3)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  have e13 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op (op x4 x0) (op (op x4 x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) (op x0 x2)) x0) (op h (op h x0))), (e6 x0 x1 x2 h)⟩) (op (op (op (op x0 x1) (op x0 x2)) x0) (op (op x4 x0) (op (op x4 x0) x0))) x4 (e6 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x1 x0)) x1) (op x0 (op x0 x1))) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x1 x0)) x1) (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e14 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) (op x1 x0)) x1) (op x0 (op x0 x1))) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op (op x1 x0) (op x1 x0)) x1) (op x0 (op x0 x1))) x1) = x0))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e14 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) x1) (op (op x0 x1) (op (op x0 x1) x1)))).trans ((e13 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) x1) (op (op x0 x1) (op (op x0 x1) x1))) = x0))
  have e24 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x2)) x0) x3) x0) = (i1 x3 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) (op x0 x2)) x0) h) x0)) (e7 x3 x0).symm) : (op (op (op (op (op x0 x1) (op x0 x2)) x0) x3) x0) = (op (op (op (op (op x0 x1) (op x0 x2)) x0) (op (i1 x3 x0) (op (i1 x3 x0) x0))) x0)).trans ((e6 x0 x1 x2 (i1 x3 x0)) : (op (op (op (op (op x0 x1) (op x0 x2)) x0) (op (i1 x3 x0) (op (i1 x3 x0) x0))) x0) = (i1 x3 x0)))
  have e27 : ∀ (x0 x1 : M), (i1 (op (d1 x0 x1) x0) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (d1 x0 x1) h) x1)) (e16 x0 x1).symm) : (i1 (op (d1 x0 x1) x0) x1) = (i1 (op (d1 x0 x1) (op (d1 x0 x1) x1)) x1)).trans ((e8 (d1 x0 x1) x1) : (i1 (op (d1 x0 x1) (op (d1 x0 x1) x1)) x1) = (d1 x0 x1)))
  have e56 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) x3) = (d1 (i1 x3 x0) x0) := fun x0 x1 x2 x3 => (((e17 (op (op (op (op x0 x1) (op x0 x2)) x0) x3) x0).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) x3) = (d1 (op (op (op (op (op x0 x1) (op x0 x2)) x0) x3) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e24 x0 x1 x2 x3)) : (d1 (op (op (op (op (op x0 x1) (op x0 x2)) x0) x3) x0) x0) = (d1 (i1 x3 x0) x0)))
  have e64 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (i1 x0 x1) x1) x0) = (op (op (op x1 x2) (op x1 x3)) x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e56 x1 x2 x3 x0).symm) : (d1 (d1 (i1 x0 x1) x1) x0) = (d1 (op (op (op (op x1 x2) (op x1 x3)) x1) x0) x0)).trans ((e17 (op (op (op x1 x2) (op x1 x3)) x1) x0) : (d1 (op (op (op (op x1 x2) (op x1 x3)) x1) x0) x0) = (op (op (op x1 x2) (op x1 x3)) x1)))
  have e73 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op x0 x2)) = (d1 (d1 (d1 (i1 x3 x0) x0) x3) x0) := fun x0 x1 x2 x3 => (((e17 (op (op x0 x1) (op x0 x2)) x0).symm : (op (op x0 x1) (op x0 x2)) = (d1 (op (op (op x0 x1) (op x0 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e64 x3 x0 x1 x2).symm) : (d1 (op (op (op x0 x1) (op x0 x2)) x0) x0) = (d1 (d1 (d1 (i1 x3 x0) x0) x3) x0)))
  have e112 : ∀ (x0 x1 x2 x3 x4 : M), (op (op x0 x1) (op x0 x2)) = (op (op x0 x3) (op x0 x4)) := fun x0 x1 x2 x3 x4 => ((((e17 (op (op x0 x1) (op x0 x2)) x0).symm : (op (op x0 x1) (op x0 x2)) = (d1 (op (op (op x0 x1) (op x0 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e64 x0 x0 x1 x2).symm) : (d1 (op (op (op x0 x1) (op x0 x2)) x0) x0) = (d1 (d1 (d1 (i1 x0 x0) x0) x0) x0))).trans ((e73 x0 x3 x4 x0).symm : (d1 (d1 (d1 (i1 x0 x0) x0) x0) x0) = (op (op x0 x3) (op x0 x4))))
  have e124 : ∀ (x0 x1 x2 x3 x4 : M), (op x0 x1) = (d1 (op (op x0 x2) (op x0 x3)) (op x0 x4)) := fun x0 x1 x2 x3 x4 => (((e17 (op x0 x1) (op x0 x4)).symm : (op x0 x1) = (d1 (op (op x0 x1) (op x0 x4)) (op x0 x4))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x4))) (e112 x0 x1 x4 x2 x3)) : (d1 (op (op x0 x1) (op x0 x4)) (op x0 x4)) = (d1 (op (op x0 x2) (op x0 x3)) (op x0 x4))))
  have e146 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((e17 (op x0 x1) (op x0 x0)).symm : (op x0 x1) = (d1 (op (op x0 x1) (op x0 x0)) (op x0 x0))).trans ((e124 x0 x2 x1 x0 x0).symm : (d1 (op (op x0 x1) (op x0 x0)) (op x0 x0)) = (op x0 x2)))
  have e181 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e146 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e16 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e185 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x1) = (d1 (i1 x2 x1) x1) := fun x0 x1 x2 => ((((e56 x1 x0 x0 x0).symm : (d1 (i1 x0 x1) x1) = (op (op (op (op x1 x0) (op x1 x0)) x1) x0)).trans ((e146 (op (op (op x1 x0) (op x1 x0)) x1) x0 x2) : (op (op (op (op x1 x0) (op x1 x0)) x1) x0) = (op (op (op (op x1 x0) (op x1 x0)) x1) x2))).trans ((e56 x1 x0 x0 x2) : (op (op (op (op x1 x0) (op x1 x0)) x1) x2) = (d1 (i1 x2 x1) x1)))
  have e272 : ∀ (x0 x1 : M), (i1 x0 x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e181 x0 x1 x0).symm) : (i1 x0 x1) = (i1 (op (d1 x0 x1) x0) x1)).trans ((e27 x0 x1) : (i1 (op (d1 x0 x1) x0) x1) = (d1 x0 x1)))
  have e273 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x1) = (d1 (d1 x2 x1) x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 h x1)) (e272 x0 x1).symm) : (d1 (d1 x0 x1) x1) = (d1 (i1 x0 x1) x1)).trans ((e185 x0 x1 x2) : (d1 (i1 x0 x1) x1) = (d1 (i1 x2 x1) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e272 x2 x1)) : (d1 (i1 x2 x1) x1) = (d1 (d1 x2 x1) x1)))
  have e274 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e181 (d1 x0 x1) x1 x0).symm : (d1 x0 x1) = (op (d1 (d1 x0 x1) x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e273 x2 x1 x0).symm) : (op (d1 (d1 x0 x1) x1) x0) = (op (d1 (d1 x2 x1) x1) x0))).trans ((e181 (d1 x2 x1) x1 x0) : (op (d1 (d1 x2 x1) x1) x0) = (d1 x2 x1)))
  have e281 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e181 x0 x0 x0).symm : x0 = (op (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e274 x1 x0 x0).symm) : (op (d1 x0 x0) x0) = (op (d1 x1 x0) x0))).trans ((e181 x1 x0 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e281 ua ua).symm.trans (e281 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x3)) x1) (op x0 (op x0 x1))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

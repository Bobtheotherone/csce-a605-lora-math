import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x1 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x1 x1) (op x2 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x0 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x0 x0) (op x2 x0)))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c900)) (op (op c910 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c910 c910) (op c900 c910))))) s2_4) : (op c910 (op (op c900 (op c910 c900)) (op (op c910 c910) (op c900 c910)))) = (op c910 (op (op c901 (op c910 c901)) (op (op c910 c910) (op c900 c910)))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op c910 c901)) (op (op c910 c910) (op c900 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x0 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x0 x0) (op x2 x0)))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e13 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x0 (op x0 x3))) (op (op x0 x0) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 h)) (op (op x0 x0) (op x2 x0))), (e6 x0 h x2)⟩) (op (op (op x0 x3) (op x0 (op x0 x3))) (op (op x0 x0) (op x2 x0))) x3 (e6 x0 (op x0 x3) x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) (op (op x1 x1) (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op (op x1 x1) (op x0 x1))), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e14 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x0 x1)) (op (op x0 x0) (op x1 x0))))).trans ((e6 x0 x1 x1) : (op x0 (op (op x1 (op x0 x1)) (op (op x0 x0) (op x1 x0)))) = x1))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e14 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x0) (op (op x0 x1) x0)))).trans ((e13 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x0) (op (op x0 x1) x0))) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x0 x0) (op x2 x0)))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) (op x2 x0))))) (e7 x1 x0).symm) : (op x0 (op x1 (op (op x0 x0) (op x2 x0)))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op (op x0 x0) (op x2 x0))))).trans ((e6 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op (op x0 x0) (op x2 x0)))) = (i1 x1 x0)))
  have e31 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = (d1 x1 (i1 x1 x0)) := fun x0 x1 => (((e17 (i1 x1 x0) (op x0 (i1 x1 x0))).symm : (op x0 (i1 x1 x0)) = (d1 (op (i1 x1 x0) (op x0 (i1 x1 x0))) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x0))) (e7 x1 x0)) : (d1 (op (i1 x1 x0) (op x0 (i1 x1 x0))) (i1 x1 x0)) = (d1 x1 (i1 x1 x0))))
  have e42 : ∀ (x0 x1 : M), (d1 (d1 x0 (i1 x0 x1)) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e31 x1 x0).symm) : (d1 (d1 x0 (i1 x0 x1)) x1) = (d1 (op x1 (i1 x0 x1)) x1)).trans ((e17 x1 (i1 x0 x1)) : (d1 (op x1 (i1 x0 x1)) x1) = (i1 x0 x1)))
  have e59 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x1) (op x2 x1))) = (d1 (i1 x0 x1) x1) := fun x0 x1 x2 => (((e17 x1 (op x0 (op (op x1 x1) (op x2 x1)))).symm : (op x0 (op (op x1 x1) (op x2 x1))) = (d1 (op x1 (op x0 (op (op x1 x1) (op x2 x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e22 x1 x0 x2)) : (d1 (op x1 (op x0 (op (op x1 x1) (op x2 x1)))) x1) = (d1 (i1 x0 x1) x1)))
  have e71 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 x0)) = (d1 (d1 (i1 x2 x0) x0) x2) := fun x0 x1 x2 => (((e17 x2 (op (op x0 x0) (op x1 x0))).symm : (op (op x0 x0) (op x1 x0)) = (d1 (op x2 (op (op x0 x0) (op x1 x0))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e59 x2 x0 x1)) : (d1 (op x2 (op (op x0 x0) (op x1 x0))) x2) = (d1 (d1 (i1 x2 x0) x0) x2)))
  have e87 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d1 (d1 (i1 x2 x1) x1) x2) (op x1 x1)) := fun x0 x1 x2 => (((e17 (op x1 x1) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x1 x1) (op x0 x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e71 x1 x0 x2)) : (d1 (op (op x1 x1) (op x0 x1)) (op x1 x1)) = (d1 (d1 (d1 (i1 x2 x1) x1) x2) (op x1 x1))))
  have e115 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e17 (op x1 x1) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x1 x1) (op x0 x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e71 x1 x0 x0)) : (d1 (op (op x1 x1) (op x0 x1)) (op x1 x1)) = (d1 (d1 (d1 (i1 x0 x1) x1) x0) (op x1 x1)))).trans ((e87 x2 x1 x0).symm : (d1 (d1 (d1 (i1 x0 x1) x1) x0) (op x1 x1)) = (op x2 x1)))
  have e118 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1)) (e115 x2 (op x1 x2) x0).symm) : (i1 (op x0 (op x1 x2)) x1) = (i1 (op x2 (op x1 x2)) x1)).trans ((e8 x2 x1) : (i1 (op x2 (op x1 x2)) x1) = x2))
  have e119 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op x0 h) x2)) (e115 x2 x0 x1).symm) : (i1 (op x0 (op x1 x0)) x2) = (i1 (op x0 (op x2 x0)) x2)).trans ((e8 x0 x2) : (i1 (op x0 (op x2 x0)) x2) = x0))
  have e122 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e115 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e16 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e136 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e122 x1 x0 x2).symm) : (d1 x0 x1) = (d1 (op x1 (d1 x0 x2)) x1)).trans ((e17 x1 (d1 x0 x2)) : (d1 (op x1 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e169 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2) (op x1 (i1 x3 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op h (op x1 h)), (e119 h x1 x2)⟩) (op (i1 x3 x2) (op x1 (i1 x3 x2))) x3 (e119 (i1 x3 x2) x1 x2)
  obtain ⟨d2, e170⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e171 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d2 x0) := fun x0 => ((e170 x0).symm : (op x0 (op x0 x0)) = (d2 x0))
  have e172 : ∀ (x0 x1 : M), (i1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e170 x0)) : (i1 (d2 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e119 x0 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e173 : ∀ (x0 x1 : M), (d2 (i1 x0 x1)) = x0 := fun x0 x1 => (((e170 (i1 x0 x1)) : (d2 (i1 x0 x1)) = (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e169 (i1 x0 x1) x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1))) = x0))
  have e185 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0) x0) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 (d1 (d2 x0) h) x1)) (e172 x0 x1).symm) : (d1 (d1 (d2 x0) x0) x1) = (d1 (d1 (d2 x0) (i1 (d2 x0) x1)) x1)).trans ((e42 (d2 x0) x1) : (d1 (d1 (d2 x0) (i1 (d2 x0) x1)) x1) = (i1 (d2 x0) x1))).trans ((e172 x0 x1) : (i1 (d2 x0) x1) = x0))
  have e192 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x2) := fun x0 x1 x2 => (((e173 (op x0 (op x1 x2)) x1).symm : (op x0 (op x1 x2)) = (d2 (i1 (op x0 (op x1 x2)) x1))).trans ((congrArg (fun (h : M) => (d2 h)) (e118 x0 x1 x2)) : (d2 (i1 (op x0 (op x1 x2)) x1)) = (d2 x2)))
  have e197 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = (d2 (op x1 x1)) := fun x0 x1 => ((((e122 (op x1 x1) (d1 (i1 x0 x1) x1) x0).symm : (d1 (i1 x0 x1) x1) = (op (op x1 x1) (d1 (d1 (i1 x0 x1) x1) x0))).trans ((congrArg (fun (h : M) => (op (op x1 x1) h)) (e71 x1 x1 x0).symm) : (op (op x1 x1) (d1 (d1 (i1 x0 x1) x1) x0)) = (op (op x1 x1) (op (op x1 x1) (op x1 x1))))).trans ((e171 (op x1 x1)) : (op (op x1 x1) (op (op x1 x1) (op x1 x1))) = (d2 (op x1 x1))))
  have e233 : ∀ (x0 x1 x2 : M), (d1 (d1 (d2 x0) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e136 (d2 x0) x0 x1).symm) : (d1 (d1 (d2 x0) x1) x2) = (d1 (d1 (d2 x0) x0) x2)).trans ((e185 x0 x2) : (d1 (d1 (d2 x0) x0) x2) = x0))
  have e236 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 (d1 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e122 x0 x1 x2).symm) : (op x0 x1) = (op x0 (op x0 (d1 x1 x2)))).trans ((e192 x0 x0 (d1 x1 x2)) : (op x0 (op x0 (d1 x1 x2))) = (d2 (d1 x1 x2))))
  have e259 : ∀ (x1 x2 x3 : M), (d2 (d1 (d1 x3 x1) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 (d1 h x1) x2)) (fun (h : M) => ⟨(d2 h), (e233 h x1 x2)⟩) (d2 (d1 (d1 x3 x1) x2)) x3 (e233 (d1 (d1 x3 x1) x2) x1 x2)
  have e260 : ∀ (x0 x1 x2 : M), (d2 (d1 (d1 x0 x1) x2)) = x0 := fun x0 x1 x2 => ((e259 x1 x2 x0) : (d2 (d1 (d1 x0 x1) x2)) = x0)
  obtain ⟨d3, e265⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d1 (d1 x0 x0) x0) := ⟨fun x0 => (d1 (d1 x0 x0) x0), fun x0 => rfl⟩
  have e267 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e265 x0)) : (d2 (d3 x0)) = (d2 (d1 (d1 x0 x0) x0))).trans ((e260 x0 x0 x0) : (d2 (d1 (d1 x0 x0) x0)) = x0))
  have e275 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e267 x0).symm) : (i1 x0 x1) = (i1 (d2 (d3 x0)) x1)).trans ((e172 (d3 x0) x1) : (i1 (d2 (d3 x0)) x1) = (d3 x0)))
  have e289 : ∀ (x0 x1 x2 : M), (op x0 (d2 (d1 x1 x2))) = (d2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e236 x0 x1 x2).symm) : (op x0 (d2 (d1 x1 x2))) = (op x0 (op x0 x1))).trans ((e192 x0 x0 x1) : (op x0 (op x0 x1)) = (d2 x1)))
  have e485 : ∀ (x0 x1 : M), (d1 (d3 x0) x1) = (d2 (op x1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e275 x0 x1).symm) : (d1 (d3 x0) x1) = (d1 (i1 x0 x1) x1)).trans ((e197 x0 x1) : (d1 (i1 x0 x1) x1) = (d2 (op x1 x1))))
  have e511 : ∀ (x0 x1 x2 : M), (op x0 (d2 (d2 (op x1 x1)))) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (d2 h))) (e485 x2 x1).symm) : (op x0 (d2 (d2 (op x1 x1)))) = (op x0 (d2 (d1 (d3 x2) x1)))).trans ((e289 x0 (d3 x2) x1) : (op x0 (d2 (d1 (d3 x2) x1))) = (d2 (d3 x2)))).trans ((e267 x2) : (d2 (d3 x2)) = x2))
  intro ua ub
  exact (e511 ua ua ua).symm.trans (e511 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x1 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) (op x1 (op x1 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) (op x1 (op x1 x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) = x1)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 c900) c900) (op (op c900 c900) c900)) (op c900 (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) c900) h) (op c900 (op c900 c900)))) s2_4) : (op (op (op (op c900 c900) c900) (op (op c900 c900) c900)) (op c900 (op c900 c900))) = (op (op (op (op c900 c900) c900) (op (op c901 c901) c901)) (op c900 (op c900 c900))))).trans ((s2_3 c900 c901 c901) : (op (op (op (op c900 c900) c900) (op (op c901 c901) c901)) (op c900 (op c900 c900))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => j2 (i1 (op (op x0 x0) x0)) x0 (e2 (op (op x0 x0) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) = x1)
  have e8 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op (op x0 x0) x0)) = x0)
  have e11 : ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(op (op h h) h), (e8 h)⟩) (op (op (i1 x1) (i1 x1)) (i1 x1)) x1 (e8 (i1 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e14 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e12 x0)) : (i1 (d1 x0)) = (i1 (op (op x0 x0) x0))).trans ((e8 x0) : (i1 (op (op x0 x0) x0)) = x0))
  have e15 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => (((e12 (i1 x0)) : (d1 (i1 x0)) = (op (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e11 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (d1 x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (op x1 x2) x1)) (op x0 (op x0 x0)))) (e13 x0).symm) : (op (op (d1 x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) = (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 (op x0 x0)))).trans ((e6 x0 x1 x2) : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) = x1))
  have e25 : ∀ (x0 x2 x3 : M), (op (d1 x0) (op (op (op x3 (op x0 (op x0 x0))) x2) (op x3 (op x0 (op x0 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 (op x0 x0)))) (fun (h : M) => ⟨(op (d1 x0) (op (op h x2) h)), (e24 x0 h x2)⟩) (op (d1 x0) (op (op (op x3 (op x0 (op x0 x0))) x2) (op x3 (op x0 (op x0 x0))))) x3 (e24 x0 (op x3 (op x0 (op x0 x0))) x2)
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x1) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (d1 x1) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (d1 x0) (d1 x1)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0) h)) (e13 x1).symm) : (op (d1 x0) (d1 x1)) = (op (d1 x0) (op (op x1 x1) x1))).trans ((e26 x1 x0).symm : (op (d1 x0) (op (op x1 x1) x1)) = (d2 x1 x0)))
  have e29 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 (op x1 x1))) x1) = x0 := fun x0 x1 => (((e26 (op x0 (op x1 (op x1 x1))) x1) : (d2 (op x0 (op x1 (op x1 x1))) x1) = (op (d1 x1) (op (op (op x0 (op x1 (op x1 x1))) (op x0 (op x1 (op x1 x1)))) (op x0 (op x1 (op x1 x1)))))).trans ((e25 x1 (op x0 (op x1 (op x1 x1))) x0) : (op (d1 x1) (op (op (op x0 (op x1 (op x1 x1))) (op x0 (op x1 (op x1 x1)))) (op x0 (op x1 (op x1 x1))))) = x0))
  have e40 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (d2 x1 (i1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e15 x0).symm) : (op x0 (d1 x1)) = (op (d1 (i1 x0)) (d1 x1))).trans ((e27 (i1 x0) x1) : (op (d1 (i1 x0)) (d1 x1)) = (d2 x1 (i1 x0))))
  have e41 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (d2 (i1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0) h)) (e15 x1).symm) : (op (d1 x0) x1) = (op (d1 x0) (d1 (i1 x1)))).trans ((e27 x0 (i1 x1)) : (op (d1 x0) (d1 (i1 x1))) = (d2 (i1 x1) x0)))
  have e51 : ∀ (x1 x2 : M), (op (d2 x2 x1) (op x1 (op x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op h (op x1 (op x1 x1))), (e29 h x1)⟩) (op (d2 x2 x1) (op x1 (op x1 x1))) x2 (e29 (d2 x2 x1) x1)
  obtain ⟨d3, e52⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op x1 (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x1))), fun x0 x1 => rfl⟩
  have e53 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x1))) = (d3 x0 x1) := fun x0 x1 => ((e52 x0 x1).symm : (op x0 (op x1 (op x1 x1))) = (d3 x0 x1))
  have e54 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e52 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op x0 (op x1 (op x1 x1))) x1)).trans ((e29 x0 x1) : (d2 (op x0 (op x1 (op x1 x1))) x1) = x0))
  have e55 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e52 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (d2 x0 x1) (op x1 (op x1 x1)))).trans ((e51 x1 x0) : (op (d2 x0 x1) (op x1 (op x1 x1))) = x0))
  have e57 : ∀ (x0 x1 x2 : M), (op (d1 x0) (op (op x1 x2) x1)) = (d2 x1 x0) := fun x0 x1 x2 => (((e29 (op (d1 x0) (op (op x1 x2) x1)) x0).symm : (op (d1 x0) (op (op x1 x2) x1)) = (d2 (op (op (d1 x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e24 x0 x1 x2)) : (d2 (op (op (d1 x0) (op (op x1 x2) x1)) (op x0 (op x0 x0))) x0) = (d2 x1 x0)))
  have e69 : ∀ (x0 x1 : M), (d2 (i1 x0) (i1 x1)) = (op x1 x0) := fun x0 x1 => (((e40 x1 (i1 x0)).symm : (d2 (i1 x0) (i1 x1)) = (op x1 (d1 (i1 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e15 x0)) : (op x1 (d1 (i1 x0))) = (op x1 x0)))
  obtain ⟨d4, e88⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d2 x1 (i1 x0)) x0) := ⟨fun x0 x1 => (op (d2 x1 (i1 x0)) x0), fun x0 x1 => rfl⟩
  have e89 : ∀ (x0 x1 : M), (op (d2 x0 (i1 x1)) x1) = (d4 x1 x0) := fun x0 x1 => ((e88 x1 x0).symm : (op (d2 x0 (i1 x1)) x1) = (d4 x1 x0))
  have e103 : ∀ (x0 x1 : M), (d4 x0 (d3 x1 (i1 x0))) = (op x1 x0) := fun x0 x1 => (((e89 (d3 x1 (i1 x0)) x0).symm : (d4 x0 (d3 x1 (i1 x0))) = (op (d2 (d3 x1 (i1 x0)) (i1 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e54 x1 (i1 x0))) : (op (d2 (d3 x1 (i1 x0)) (i1 x0)) x0) = (op x1 x0)))
  have e105 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d4 x0 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e69 x1 x0).symm) : (op (op x0 x1) x0) = (op (d2 (i1 x1) (i1 x0)) x0)).trans ((e89 (i1 x1) x0) : (op (d2 (i1 x1) (i1 x0)) x0) = (d4 x0 (i1 x1))))
  have e130 : ∀ (x0 x1 x2 : M), (d2 (i1 (d4 x0 (i1 x1))) x2) = (d2 x0 x2) := fun x0 x1 x2 => ((((e41 x2 (d4 x0 (i1 x1))).symm : (d2 (i1 (d4 x0 (i1 x1))) x2) = (op (d1 x2) (d4 x0 (i1 x1)))).trans ((congrArg (fun (h : M) => (op (d1 x2) h)) (e105 x0 x1).symm) : (op (d1 x2) (d4 x0 (i1 x1))) = (op (d1 x2) (op (op x0 x1) x0)))).trans ((e57 x2 x0 x1) : (op (d1 x2) (op (op x0 x1) x0)) = (d2 x0 x2)))
  have e132 : ∀ (x0 x1 : M), (i1 (d4 x0 (i1 x1))) = x0 := fun x0 x1 => ((((e55 (i1 (d4 x0 (i1 x1))) x0).symm : (i1 (d4 x0 (i1 x1))) = (d3 (d2 (i1 (d4 x0 (i1 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e130 x0 x1 x0)) : (d3 (d2 (i1 (d4 x0 (i1 x1))) x0) x0) = (d3 (d2 x0 x0) x0))).trans ((e55 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e142 : ∀ (x0 x1 : M), (i1 (d4 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d4 x0 h))) (e14 x1).symm) : (i1 (d4 x0 x1)) = (i1 (d4 x0 (i1 (d1 x1))))).trans ((e132 x0 (d1 x1)) : (i1 (d4 x0 (i1 (d1 x1)))) = x0))
  have e170 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e103 x1 x0).symm) : (i1 (op x0 x1)) = (i1 (d4 x1 (d3 x0 (i1 x1))))).trans ((e142 x1 (d3 x0 (i1 x1))) : (i1 (d4 x1 (d3 x0 (i1 x1)))) = x1))
  have e179 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1) := fun x0 x1 => (((e15 (op x0 x1)).symm : (op x0 x1) = (d1 (i1 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h)) (e170 x0 x1)) : (d1 (i1 (op x0 x1))) = (d1 x1)))
  have e180 : ∀ (x0 x1 : M), (i1 (d3 x0 x1)) = (op x1 (op x1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e53 x0 x1).symm) : (i1 (d3 x0 x1)) = (i1 (op x0 (op x1 (op x1 x1))))).trans ((e170 x0 (op x1 (op x1 x1))) : (i1 (op x0 (op x1 (op x1 x1)))) = (op x1 (op x1 x1))))
  have e181 : ∀ (x0 x1 : M), (i1 (d2 (i1 x0) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e41 x1 x0).symm) : (i1 (d2 (i1 x0) x1)) = (i1 (op (d1 x1) x0))).trans ((e170 (d1 x1) x0) : (i1 (op (d1 x1) x0)) = x0))
  have e192 : ∀ (x1 x2 : M), (i1 (i1 (d2 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 (d2 h x1))) (fun (h : M) => ⟨(i1 h), (e181 h x1)⟩) (i1 (i1 (d2 x2 x1))) x2 (e181 (i1 (d2 x2 x1)) x1)
  have e193 : ∀ (x0 x1 : M), (i1 (i1 (d2 x0 x1))) = x0 := fun x0 x1 => ((e192 x1 x0) : (i1 (i1 (d2 x0 x1))) = x0)
  have e194 : ∀ (x0 x1 : M), (i1 (d2 x0 x1)) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d2 h x1))) (e14 x0).symm) : (i1 (d2 x0 x1)) = (i1 (d2 (i1 (d1 x0)) x1))).trans ((e181 (d1 x0) x1) : (i1 (d2 (i1 (d1 x0)) x1)) = (d1 x0)))
  have e201 : ∀ (x0 x1 : M), (d3 x0 x1) = (i1 (i1 x0)) := fun x0 x1 => (((e193 (d3 x0 x1) x1).symm : (d3 x0 x1) = (i1 (i1 (d2 (d3 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (i1 (i1 h))) (e54 x0 x1)) : (i1 (i1 (d2 (d3 x0 x1) x1))) = (i1 (i1 x0))))
  have e216 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e201 (d2 x0 x1) x2) : (d3 (d2 x0 x1) x2) = (i1 (i1 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (i1 h)) (e194 x0 x1)) : (i1 (i1 (d2 x0 x1))) = (i1 (d1 x0)))).trans ((e14 x0) : (i1 (d1 x0)) = x0))
  have e294 : ∀ (x0 x1 : M), (i1 (d3 x0 x1)) = (d1 (d1 x1)) := fun x0 x1 => ((((e180 x0 x1) : (i1 (d3 x0 x1)) = (op x1 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e179 x1 x1)) : (op x1 (op x1 x1)) = (op x1 (d1 x1)))).trans ((e179 x1 (d1 x1)) : (op x1 (d1 x1)) = (d1 (d1 x1))))
  have e300 : ∀ (x0 x1 : M), (i1 x0) = (d1 (d1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e216 x0 x0 x1).symm) : (i1 x0) = (i1 (d3 (d2 x0 x0) x1))).trans ((e294 (d2 x0 x0) x1) : (i1 (d3 (d2 x0 x0) x1)) = (d1 (d1 x1))))
  have e303 : ∀ (x0 x1 : M), (d1 (d1 x0)) = x1 := fun x0 x1 => (((e300 (d1 x1) x0).symm : (d1 (d1 x0)) = (i1 (d1 x1))).trans ((e14 x1) : (i1 (d1 x1)) = x1))
  intro ua ub
  exact (e303 ua ua).symm.trans (e303 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) (op x1 (op x1 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

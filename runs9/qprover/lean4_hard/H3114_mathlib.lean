import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x1) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x1) x1) (op x0 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 x0) x0) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op (op x1 x0) x0) (op x2 x2)) x0))) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op (op c900 c900) c900) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c900 c900)) c900))) = (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c901 c901)) c900))))).trans ((s2_3 c900 c900 c901) : (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c901 c901)) c900))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 x0) x0) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op (op x1 x0) x0) (op x2 x2)) x0))) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x2) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x2) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op x2 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e13 x2 x0 x1).symm : (op (op (op x0 x1) x1) (op x2 x2)) = (d1 x2 x0 x1))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x2) = (d1 (i1 x2) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x1) h)) (e7 x2).symm) : (op (op (op x0 x1) x1) x2) = (op (op (op x0 x1) x1) (op (i1 x2) (i1 x2)))).trans ((e14 x0 x1 (i1 x2)) : (op (op (op x0 x1) x1) (op (i1 x2) (i1 x2))) = (d1 (i1 x2) x0 x1)))
  have e50 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x0 (op (d1 h x2 x0) x0)))) (e8 x1).symm) : (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = (op x0 (op x0 (op (d1 (i1 (op x1 x1)) x2 x0) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e24 x2 x0 (op x1 x1)).symm) : (op x0 (op x0 (op (d1 (i1 (op x1 x1)) x2 x0) x0))) = (op x0 (op x0 (op (op (op (op x2 x0) x0) (op x1 x1)) x0))))).trans ((e6 x0 x2 x1) : (op x0 (op x0 (op (op (op (op x2 x0) x0) (op x1 x1)) x0))) = x1))
  have e51 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2 x0) x0)), (e50 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x2 x0) x0)) x3 (e50 x0 (op x0 x3) x2)
  obtain ⟨d2, e52⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0 x1) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0 x1) x1)), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e52 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e50 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e55 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e52 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0))).trans ((e51 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0)) = x1))
  have e57 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e50 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x2 x0) x0) x3 (e50 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d3, e58⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e60 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e58 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e50 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e61 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e58 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0)).trans ((e57 x0 (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0) = x1))
  have e62 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e57 x0 x2 x1) : (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1)
  have e74 : ∀ (x0 x1 x2 : M), (d1 (i1 (d2 x0 (op (op x1 x2) x2))) x1 x2) = x0 := fun x0 x1 x2 => (((e24 x1 x2 (d2 x0 (op (op x1 x2) x2))).symm : (d1 (i1 (d2 x0 (op (op x1 x2) x2))) x1 x2) = (op (op (op x1 x2) x2) (d2 x0 (op (op x1 x2) x2)))).trans ((e54 (op (op x1 x2) x2) x0) : (op (op (op x1 x2) x2) (d2 x0 (op (op x1 x2) x2))) = x0))
  have e93 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e55 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e60 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e100 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d3 x0 x2) := fun x0 x1 x2 => (((e61 x2 (op (d1 x0 x1 x2) x2)).symm : (op (d1 x0 x1 x2) x2) = (d3 (op x2 (op x2 (op (d1 x0 x1 x2) x2))) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e50 x2 x0 x1)) : (d3 (op x2 (op x2 (op (d1 x0 x1 x2) x2))) x2) = (d3 x0 x2)))
  have e142 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 (op x1 x0)) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 (op x1 x0)) x2 x1))) (e62 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 (op x1 x0)) x2 x1)) = (d2 (op (d1 (op x1 (op x1 x0)) x2 x1) x1) (d1 (op x1 (op x1 x0)) x2 x1))).trans ((e55 (d1 (op x1 (op x1 x0)) x2 x1) x1) : (d2 (op (d1 (op x1 (op x1 x0)) x2 x1) x1) (d1 (op x1 (op x1 x0)) x2 x1)) = x1))
  have e200 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d1 x0 x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x2 x1))) (e100 x0 x2 x1).symm) : (d2 (d3 x0 x1) (d1 x0 x2 x1)) = (d2 (op (d1 x0 x2 x1) x1) (d1 x0 x2 x1))).trans ((e55 (d1 x0 x2 x1) x1) : (d2 (op (d1 x0 x2 x1) x1) (d1 x0 x2 x1)) = x1))
  have e242 : ∀ (x0 x2 x3 : M), (d1 (op (d2 x0 x3) (op (d2 x0 x3) x0)) x2 (d2 x0 x3)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op h (op h x0)) x2 h), (e142 x0 h x2)⟩) (d1 (op (d2 x0 x3) (op (d2 x0 x3) x0)) x2 (d2 x0 x3)) x3 (e142 x0 (d2 x0 x3) x2)
  obtain ⟨d4, e243⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op x0 (op x0 x1)) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 (op x0 x1)) x0 x0), fun x0 x1 => rfl⟩
  have e244 : ∀ (x0 x1 : M), (d1 (op x0 (op x0 x1)) x0 x0) = (d4 x0 x1) := fun x0 x1 => ((e243 x0 x1).symm : (d1 (op x0 (op x0 x1)) x0 x0) = (d4 x0 x1))
  have e245 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e243 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1))).trans ((e142 x0 x1 x1) : (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1)) = x1))
  have e246 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e243 (d2 x0 x1) x0) : (d4 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) (op (d2 x0 x1) x0)) (d2 x0 x1) (d2 x0 x1))).trans ((e242 x0 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) (op (d2 x0 x1) x0)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e255 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e245 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (d2 x1 (d4 x0 x1)))).trans ((e54 (d4 x0 x1) x1) : (op (d4 x0 x1) (d2 x1 (d4 x0 x1))) = x1))
  have e262 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x2 (d3 x0 x2)) := fun x0 x1 x2 => (((e246 (d3 x0 x2) (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d4 (d2 (d3 x0 x2) (d1 x0 x1 x2)) (d3 x0 x2))).trans ((congrArg (fun (h : M) => (d4 h (d3 x0 x2))) (e200 x0 x2 x1)) : (d4 (d2 (d3 x0 x2) (d1 x0 x1 x2)) (d3 x0 x2)) = (d4 x2 (d3 x0 x2))))
  have e271 : ∀ (x0 x1 : M), (d4 x0 (d3 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => ((((e244 x0 (d3 x1 x0)).symm : (d4 x0 (d3 x1 x0)) = (d1 (op x0 (op x0 (d3 x1 x0))) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x0 x0)) (e93 x0 x1)) : (d1 (op x0 (op x0 (d3 x1 x0))) x0 x0) = (d1 (op x0 (d2 x1 x0)) x0 x0))).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e54 x0 x1)) : (d1 (op x0 (d2 x1 x0)) x0 x0) = (d1 x1 x0 x0)))
  have e298 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((e271 x1 x0).symm : (d1 x0 x1 x1) = (d4 x1 (d3 x0 x1))).trans ((e262 x0 x2 x1).symm : (d4 x1 (d3 x0 x1)) = (d1 x0 x2 x1)))
  have e396 : ∀ (x0 x1 x2 : M), (d1 (i1 (d2 x0 (op x1 x2))) x2 x2) = x0 := fun x0 x1 x2 => ((((e298 (i1 (d2 x0 (op x1 x2))) x2 (d4 x2 x1)) : (d1 (i1 (d2 x0 (op x1 x2))) x2 x2) = (d1 (i1 (d2 x0 (op x1 x2))) (d4 x2 x1) x2)).trans ((congrArg (fun (h : M) => (d1 (i1 (d2 x0 (op h x2))) (d4 x2 x1) x2)) (e255 x2 x1).symm) : (d1 (i1 (d2 x0 (op x1 x2))) (d4 x2 x1) x2) = (d1 (i1 (d2 x0 (op (op (d4 x2 x1) x2) x2))) (d4 x2 x1) x2))).trans ((e74 x0 (d4 x2 x1) x2) : (d1 (i1 (d2 x0 (op (op (d4 x2 x1) x2) x2))) (d4 x2 x1) x2) = x0))
  have e604 : ∀ (x0 x1 x2 : M), (d1 (i1 (d2 x0 x1)) x2 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (i1 (d2 x0 h)) x2 x2)) (e255 x2 x1).symm) : (d1 (i1 (d2 x0 x1)) x2 x2) = (d1 (i1 (d2 x0 (op (d4 x2 x1) x2))) x2 x2)).trans ((e396 x0 (d4 x2 x1) x2) : (d1 (i1 (d2 x0 (op (d4 x2 x1) x2))) x2 x2) = x0))
  have e737 : ∀ (x0 x1 x2 : M), (d1 (i1 x0) x1 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (i1 h) x1 x1)) (e245 x2 x0).symm) : (d1 (i1 x0) x1 x1) = (d1 (i1 (d2 x2 (d4 x0 x2))) x1 x1)).trans ((e604 x2 (d4 x0 x2) x1) : (d1 (i1 (d2 x2 (d4 x0 x2))) x1 x1) = x2))
  intro ua ub
  exact (e737 ua ua ua).symm.trans (e737 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x1) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

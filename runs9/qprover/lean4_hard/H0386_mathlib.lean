import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 x0))) (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 x0))) (op x0 x0))) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x2 x2))) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := (((((s2_3 c900 c900 c900).symm : c900 = (op (op (op c900 c900) (op (op c900 (op c900 (op c900 c900))) (op c900 c900))) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) (op (op c900 (op c900 h)) (op c900 c900))) c900)) s2_4) : (op (op (op c900 c900) (op (op c900 (op c900 (op c900 c900))) (op c900 c900))) c900) = (op (op (op c900 c900) (op (op c900 (op c900 (op c901 c901))) (op c900 c900))) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) (op (op c900 (op c900 (op c901 c901))) h)) c900)) s2_4) : (op (op (op c900 c900) (op (op c900 (op c900 (op c901 c901))) (op c900 c900))) c900) = (op (op (op c900 c900) (op (op c900 (op c900 (op c901 c901))) (op c901 c901))) c900))).trans ((s2_3 c900 c901 c901) : (op (op (op c900 c900) (op (op c900 (op c900 (op c901 c901))) (op c901 c901))) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 (op x1 x2))) (op x2 x2))) x0) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 (op x2 x0))) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 (op x2 x0))) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 x2))) (op x2 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e13 x2 x0 x1).symm : (op (op x0 (op x0 (op x1 x2))) (op x2 x2)) = (d1 x2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (d1 (i1 x1) x0 (i1 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e7 x1).symm) : (op (op x0 (op x0 x1)) x1) = (op (op x0 (op x0 x1)) (op (i1 x1) (i1 x1)))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 h)) (op (i1 x1) (i1 x1)))) (e7 x1).symm) : (op (op x0 (op x0 x1)) (op (i1 x1) (i1 x1))) = (op (op x0 (op x0 (op (i1 x1) (i1 x1)))) (op (i1 x1) (i1 x1))))).trans ((e14 x0 (i1 x1) (i1 x1)) : (op (op x0 (op x0 (op (i1 x1) (i1 x1)))) (op (i1 x1) (i1 x1))) = (d1 (i1 x1) x0 (i1 x1))))
  have e41 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e14 x0 x2 x1).symm) : (op (op (op x0 x0) (d1 x1 x0 x2)) x0) = (op (op (op x0 x0) (op (op x0 (op x0 (op x2 x1))) (op x1 x1))) x0)).trans ((e6 x0 x2 x1) : (op (op (op x0 x0) (op (op x0 (op x0 (op x2 x1))) (op x1 x1))) x0) = x1))
  have e42 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d1 h x0 x2)), (e41 x0 h x2)⟩) (op (op x0 x0) (d1 (op x3 x0) x0 x2)) x3 (e41 x0 (op x3 x0) x2)
  obtain ⟨d2, e43⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x1) (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e43 x1 x0).symm : (op (op x0 x0) (d1 x1 x0 x1)) = (d2 x1 x0))
  have e45 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e43 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 x1) (d1 x0 x1 x0)) x1)).trans ((e41 x1 x0 x0) : (op (op (op x1 x1) (d1 x0 x1 x0)) x1) = x0))
  have e46 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e43 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 x1) (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e42 x1 (op x0 x1) x0) : (op (op x1 x1) (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e42 x0 x2 x1) : (op (op x0 x0) (d1 (op x1 x0) x0 x2)) = x1)
  have e48 : ∀ (x0 x2 x3 : M), (d1 (op (op (op x0 x0) x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e41 x0 h x2)⟩) (d1 (op (op (op x0 x0) x3) x0) x0 x2) x3 (e41 x0 (op (op (op x0 x0) x3) x0) x2)
  have e49 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x0) x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e48 x0 x2 x1) : (d1 (op (op (op x0 x0) x1) x0) x0 x2) = x1)
  have e50 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 (i1 x0) x2)) (i1 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d1 x1 (i1 x0) x2)) (i1 x0))) (e7 x0).symm) : (op (op x0 (d1 x1 (i1 x0) x2)) (i1 x0)) = (op (op (op (i1 x0) (i1 x0)) (d1 x1 (i1 x0) x2)) (i1 x0))).trans ((e41 (i1 x0) x1 x2) : (op (op (op (i1 x0) (i1 x0)) (d1 x1 (i1 x0) x2)) (i1 x0)) = x1))
  have e67 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 (d1 (i1 x1) x0 (i1 x1)) x1) := fun x0 x1 => (((e46 (op x0 (op x0 x1)) x1).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e21 x0 x1)) : (d2 (op (op x0 (op x0 x1)) x1) x1) = (d2 (d1 (i1 x1) x0 (i1 x1)) x1)))
  have e92 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e49 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op x1 x1) (d1 x0 x1 x0)) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e44 x1 x0)) : (d1 (op (op (op x1 x1) (d1 x0 x1 x0)) x1) x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e45 x0 x1)) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e110 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 (i1 x0)) (i1 x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (i1 x0))) (fun (h : M) => ⟨(op x0 (d1 h (i1 x0) x2)), (e50 x0 h x2)⟩) (op x0 (d1 (op x3 (i1 x0)) (i1 x0) x2)) x3 (e50 x0 (op x3 (i1 x0)) x2)
  obtain ⟨d3, e111⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 (i1 x1) x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 (i1 x1) x0)), fun x0 x1 => rfl⟩
  have e113 : ∀ (x0 x1 : M), (op (d3 x0 x1) (i1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i1 x1))) (e111 x0 x1)) : (op (d3 x0 x1) (i1 x1)) = (op (op x1 (d1 x0 (i1 x1) x0)) (i1 x1))).trans ((e50 x1 x0 x0) : (op (op x1 (d1 x0 (i1 x1) x0)) (i1 x1)) = x0))
  have e114 : ∀ (x0 x1 : M), (d3 (op x0 (i1 x1)) x1) = x0 := fun x0 x1 => (((e111 (op x0 (i1 x1)) x1) : (d3 (op x0 (i1 x1)) x1) = (op x1 (d1 (op x0 (i1 x1)) (i1 x1) (op x0 (i1 x1))))).trans ((e110 x1 (op x0 (i1 x1)) x0) : (op x1 (d1 (op x0 (i1 x1)) (i1 x1) (op x0 (i1 x1)))) = x0))
  have e116 : ∀ (x0 x1 x2 : M), (d1 (i1 x0) x1 (i1 x0)) = (op (op x1 (op x1 x2)) x0) := fun x0 x1 x2 => (((((e92 (i1 x0) x1 (op x0 (d1 x2 (i1 x0) x0))) : (d1 (i1 x0) x1 (i1 x0)) = (d1 (i1 x0) x1 (op x0 (d1 x2 (i1 x0) x0)))).trans ((e14 x1 (op x0 (d1 x2 (i1 x0) x0)) (i1 x0)).symm : (d1 (i1 x0) x1 (op x0 (d1 x2 (i1 x0) x0))) = (op (op x1 (op x1 (op (op x0 (d1 x2 (i1 x0) x0)) (i1 x0)))) (op (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 h)) (op (i1 x0) (i1 x0)))) (e50 x0 x2 x0)) : (op (op x1 (op x1 (op (op x0 (d1 x2 (i1 x0) x0)) (i1 x0)))) (op (i1 x0) (i1 x0))) = (op (op x1 (op x1 x2)) (op (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 x2)) h)) (e7 x0)) : (op (op x1 (op x1 x2)) (op (i1 x0) (i1 x0))) = (op (op x1 (op x1 x2)) x0)))
  have e125 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (i1 x0) x2)) = (d3 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h (d1 x1 (i1 x0) x2))) (e7 x0).symm) : (op x0 (d1 x1 (i1 x0) x2)) = (op (op (i1 x0) (i1 x0)) (d1 x1 (i1 x0) x2))).trans ((congrArg (fun (h : M) => (op (op (i1 x0) (i1 x0)) (d1 h (i1 x0) x2))) (e113 x1 x0).symm) : (op (op (i1 x0) (i1 x0)) (d1 x1 (i1 x0) x2)) = (op (op (i1 x0) (i1 x0)) (d1 (op (d3 x1 x0) (i1 x0)) (i1 x0) x2)))).trans ((e47 (i1 x0) (d3 x1 x0) x2) : (op (op (i1 x0) (i1 x0)) (d1 (op (d3 x1 x0) (i1 x0)) (i1 x0) x2)) = (d3 x1 x0)))
  have e390 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e46 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e116 x2 x0 x1).symm) : (d2 (op (op x0 (op x0 x1)) x2) x2) = (d2 (d1 (i1 x2) x0 (i1 x2)) x2))).trans ((e67 x0 x2).symm : (d2 (d1 (i1 x2) x0 (i1 x2)) x2) = (op x0 (op x0 x2))))
  have e408 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (d3 x2 x0)) := fun x0 x1 x2 => (((e390 x0 (d1 x2 (i1 x0) x0) x1).symm : (op x0 (op x0 x1)) = (op x0 (op x0 (d1 x2 (i1 x0) x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e125 x0 x2 x0)) : (op x0 (op x0 (d1 x2 (i1 x0) x0))) = (op x0 (d3 x2 x0))))
  have e476 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 (op x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e114 x1 x0).symm) : (op x0 x1) = (op x0 (d3 (op x1 (i1 x0)) x0))).trans ((e408 x0 x2 (op x1 (i1 x0))).symm : (op x0 (d3 (op x1 (i1 x0)) x0)) = (op x0 (op x0 x2))))
  have e502 : ∀ (x0 x1 : M), (op (i1 x0) x0) = (op (i1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i1 x0) h)) (e7 x0).symm) : (op (i1 x0) x0) = (op (i1 x0) (op (i1 x0) (i1 x0)))).trans ((e476 (i1 x0) x1 (i1 x0)).symm : (op (i1 x0) (op (i1 x0) (i1 x0))) = (op (i1 x0) x1)))
  have e555 : ∀ (x0 : M), (op (i1 x0) x0) = x0 := fun x0 => (((e502 x0 (i1 x0)) : (op (i1 x0) x0) = (op (i1 x0) (i1 x0))).trans ((e7 x0) : (op (i1 x0) (i1 x0)) = x0))
  have e608 : ∀ (x0 x1 : M), (op (i1 x0) x1) = x0 := fun x0 x1 => ((((e476 (i1 x0) x1 x0) : (op (i1 x0) x1) = (op (i1 x0) (op (i1 x0) x0))).trans ((congrArg (fun (h : M) => (op (i1 x0) h)) (e555 x0)) : (op (i1 x0) (op (i1 x0) x0)) = (op (i1 x0) x0))).trans ((e555 x0) : (op (i1 x0) x0) = x0))
  have e618 : ∀ (x0 x1 : M), (d3 x0 x1) = (i1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e608 x0 (i1 x1)).symm) : (d3 x0 x1) = (d3 (op (i1 x0) (i1 x1)) x1)).trans ((e114 (i1 x0) x1) : (d3 (op (i1 x0) (i1 x1)) x1) = (i1 x0)))
  have e619 : ∀ (x0 x1 : M), (d3 x0 (i1 x1)) = x1 := fun x0 x1 => (((e125 (i1 x1) x0 x0).symm : (d3 x0 (i1 x1)) = (op (i1 x1) (d1 x0 (i1 (i1 x1)) x0))).trans ((e608 x1 (d1 x0 (i1 (i1 x1)) x0)) : (op (i1 x1) (d1 x0 (i1 (i1 x1)) x0)) = x1))
  have e667 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((e618 x0 (i1 x1)).symm : (i1 x0) = (d3 x0 (i1 x1))).trans ((e619 x0 x1) : (d3 x0 (i1 x1)) = x1))
  intro ua ub
  exact (e667 ua ua).symm.trans (e667 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 x0))) (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

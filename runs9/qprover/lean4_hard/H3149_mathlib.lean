import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x0) (op (op x1 x2) x3)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x0) (op (op x1 x2) x3)) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) x3)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x1) (op (op x0 x2) x3)) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) (op (op c910 c900) c900)) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op h (op (op c910 c900) c900)) (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) (op (op c910 c900) c900)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op (op c910 c900) c900)) (op c910 c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) (op (op c910 c900) c900)) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c901) (op (op c910 c900) c900)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op (op c910 c900) c900)) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c901 c900 c900) : (op (op (op (op (op c910 c901) (op (op c910 c900) c900)) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) c911) = (op (op c901 c910) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) x3)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x1) (op (op x0 x2) x3)) (op x0 x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) h) (op x0 x1)) x0) x0)) (s4_6 (op x0 x0) x2).symm) : (op (op (op (op (op x0 x1) x2) (op x0 x1)) x0) x0) = (op (op (op (op (op x0 x1) (op (op x0 x0) (i1 x2 (op x0 x0)))) (op x0 x1)) x0) x0)).trans ((s4_5 x0 x1 x0 (i1 x2 (op x0 x0))) : (op (op (op (op (op x0 x1) (op (op x0 x0) (i1 x2 (op x0 x0)))) (op x0 x1)) x0) x0) = x1))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) x1)) (s4_6 (op x1 x2) x0).symm) : (op (op (op x0 (op x1 x2)) x1) x1) = (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) (op x1 x2)) x1) x1)).trans ((s4_11 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) (op x1 x2)) x1) x1) = x2))
    have s4_27 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_17 x0 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1)).trans ((s4_17 (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1 x2) : (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1) = x2))
    exact (((s4_27 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s4_27 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x0 x2) x3)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x1) (op (op x0 x2) x3)) (op x0 x1)) x0) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (op (i2 x0 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) x2) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i1 x0 (op (i2 x0 x1 x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (i2 x0 x1 x2) x1))) (e9 x0 x1 x2).symm) : (i1 x0 (op (i2 x0 x1 x2) x1)) = (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1))).trans ((e8 (op (i2 x0 x1 x2) x1) x2) : (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1)) = x2))
  have e41 : ∀ (x0 x1 x3 : M), (op (i2 x0 x1 (i1 x0 x3)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (i2 x0 x1 h) x1), (e20 x0 x1 h)⟩) (op (i2 x0 x1 (i1 x0 x3)) x1) x3 (e20 x0 x1 (i1 x0 x3))
  obtain ⟨d2, e42⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e42 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (i2 x0 x1 x1) x1))).trans ((e20 x0 x1 x1) : (i1 x0 (op (i2 x0 x1 x1) x1)) = x1))
  have e45 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e42 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e41 x0 (i1 x0 x1) x1) : (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e44 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i1 x1 (d2 x0 x1)))).trans ((e7 (d2 x0 x1) x1) : (op (d2 x0 x1) (i1 x1 (d2 x0 x1))) = x1))
  have e51 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e8 x1 x0).symm) : (d2 x0 (op x1 x0)) = (d2 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e45 (op x1 x0) x1) : (d2 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  obtain ⟨d3, e135⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x0) (op (op x1 x0) x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) (op (op x1 x0) x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e136 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op (op x0 x1) x1)) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e135 x1 x0).symm : (op (op (op x0 x1) (op (op x0 x1) x1)) (op x0 x1)) = (d3 x1 x0))
  have e186 : ∀ (x0 x1 : M), (d3 x0 (d2 x0 x1)) = (op (op x1 (op x1 x0)) x1) := fun x0 x1 => (((((e136 (d2 x0 x1) x0).symm : (d3 x0 (d2 x0 x1)) = (op (op (op (d2 x0 x1) x0) (op (op (d2 x0 x1) x0) x0)) (op (d2 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op (op h (op (op (d2 x0 x1) x0) x0)) (op (d2 x0 x1) x0))) (e48 x0 x1)) : (op (op (op (d2 x0 x1) x0) (op (op (d2 x0 x1) x0) x0)) (op (d2 x0 x1) x0)) = (op (op x1 (op (op (d2 x0 x1) x0) x0)) (op (d2 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op (op x1 (op h x0)) (op (d2 x0 x1) x0))) (e48 x0 x1)) : (op (op x1 (op (op (d2 x0 x1) x0) x0)) (op (d2 x0 x1) x0)) = (op (op x1 (op x1 x0)) (op (d2 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 x0)) h)) (e48 x0 x1)) : (op (op x1 (op x1 x0)) (op (d2 x0 x1) x0)) = (op (op x1 (op x1 x0)) x1)))
  have e222 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 (d2 x1 x0))) = (op x0 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e186 x1 x0)) : (d2 x0 (d3 x1 (d2 x1 x0))) = (d2 x0 (op (op x0 (op x0 x1)) x0))).trans ((e51 x0 (op x0 (op x0 x1))) : (d2 x0 (op (op x0 (op x0 x1)) x0)) = (op x0 (op x0 x1))))
  have e225 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 (d2 x0 (op x1 x2))) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e186 x0 (op x1 x2))) : (op (op (d3 x0 (d2 x0 (op x1 x2))) x1) x1) = (op (op (op (op (op x1 x2) (op (op x1 x2) x0)) (op x1 x2)) x1) x1)).trans ((e6 x1 x2 x2 x0) : (op (op (op (op (op x1 x2) (op (op x1 x2) x0)) (op x1 x2)) x1) x1) = x2))
  have e273 : ∀ (x0 x1 x3 : M), (d3 x0 (d2 x0 (op x1 (op (op x3 x1) x1)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d3 x0 (d2 x0 (op x1 h))), (e225 x0 x1 h)⟩) (d3 x0 (d2 x0 (op x1 (op (op x3 x1) x1)))) x3 (e225 x0 x1 (op (op x3 x1) x1))
  have e274 : ∀ (x0 x1 x2 : M), (d3 x0 (d2 x0 (op x1 (op (op x2 x1) x1)))) = x2 := fun x0 x1 x2 => ((e273 x0 x1 x2) : (d3 x0 (d2 x0 (op x1 (op (op x2 x1) x1)))) = x2)
  have e277 : ∀ (x0 x1 x3 : M), (op x1 (op (op (d3 x0 (d2 x0 x3)) x1) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (d3 x0 (d2 x0 h)) x1) x1)) (fun (h : M) => ⟨(op x1 h), (e225 x0 x1 h)⟩) (op x1 (op (op (d3 x0 (d2 x0 x3)) x1) x1)) x3 (e225 x0 x1 (op (op (d3 x0 (d2 x0 x3)) x1) x1))
  have e278 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d3 x1 (d2 x1 x2)) x0) x0)) = x2 := fun x0 x1 x2 => ((e277 x1 x0 x2) : (op x0 (op (op (d3 x1 (d2 x1 x2)) x0) x0)) = x2)
  have e374 : ∀ (x0 x1 x2 : M), (d3 x0 (d2 x0 x1)) = (d3 x2 (d2 x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 x0 (d2 x0 h))) (e278 x0 x2 x1).symm) : (d3 x0 (d2 x0 x1)) = (d3 x0 (d2 x0 (op x0 (op (op (d3 x2 (d2 x2 x1)) x0) x0))))).trans ((e274 x0 x0 (d3 x2 (d2 x2 x1))) : (d3 x0 (d2 x0 (op x0 (op (op (d3 x2 (d2 x2 x1)) x0) x0)))) = (d3 x2 (d2 x2 x1))))
  have e408 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e222 x0 x1).symm : (op x0 (op x0 x1)) = (d2 x0 (d3 x1 (d2 x1 x0)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e374 x2 x0 x1).symm) : (d2 x0 (d3 x1 (d2 x1 x0))) = (d2 x0 (d3 x2 (d2 x2 x0))))).trans ((e222 x0 x2) : (d2 x0 (d3 x2 (d2 x2 x0))) = (op x0 (op x0 x2))))
  have e442 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e8 x0 (op x0 x1)).symm : (op x0 x1) = (i1 (op x0 (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e408 x0 x2 x1).symm) : (i1 (op x0 (op x0 x1)) x0) = (i1 (op x0 (op x0 x2)) x0))).trans ((e8 x0 (op x0 x2)) : (i1 (op x0 (op x0 x2)) x0) = (op x0 x2)))
  have e462 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e442 x0 (i1 x2 x0) x1).symm : (op x0 x1) = (op x0 (i1 x2 x0))).trans ((e7 x0 x2) : (op x0 (i1 x2 x0)) = x2))
  intro ua ub
  exact (e462 ua ua ua).symm.trans (e462 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x0) (op (op x1 x2) x3)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

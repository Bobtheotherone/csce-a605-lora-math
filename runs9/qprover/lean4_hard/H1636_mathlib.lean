import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 x2)) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 x2)) (op x1 x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 x2))) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 c910) (op (op c910 (op c910 c900)) (op c910 c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c910) (op (op c910 (op c910 c900)) h)) c910)) s2_4) : (op (op (op c910 c910) (op (op c910 (op c910 c900)) (op c910 c900))) c910) = (op (op (op c910 c910) (op (op c910 (op c910 c900)) (op c910 c901))) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 c910) (op (op c910 (op c910 c900)) (op c910 c901))) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 x2))) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e21 : ∀ (x0 x1 x3 : M), (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 (op x3 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 h))), (e6 x0 x1 h)⟩) (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 (op x3 x0)))) x3 (e6 x0 x1 (op x3 x0))
  have e26 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e21 x0 x1 x2) : (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 (op x2 x0)))) = x2)
  have e27 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (op x0 (op (op (op x0 x0) x3) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (op x0 h)), (e6 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (op x0 (op (op (op x0 x0) x3) x0))) x3 (e6 x0 x1 (op (op (op x0 x0) x3) x0))
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e28 x1 x0)) : (op (op (op x0 x0) (d2 x1 x0)) x0) = (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 x1))) x0)).trans ((e6 x0 x1 x1) : (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 x1))) x0) = x1))
  have e31 : ∀ (x0 x1 : M), (d2 (op (op (op x0 x0) x1) x0) x0) = x1 := fun x0 x1 => (((e28 (op (op (op x0 x0) x1) x0) x0) : (d2 (op (op (op x0 x0) x1) x0) x0) = (op (op x0 (op x0 (op (op (op x0 x0) x1) x0))) (op x0 (op (op (op x0 x0) x1) x0)))).trans ((e27 x0 (op (op (op x0 x0) x1) x0) x1) : (op (op x0 (op x0 (op (op (op x0 x0) x1) x0))) (op x0 (op (op (op x0 x0) x1) x0))) = x1))
  have e58 : ∀ (x0 x1 : M), (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x1) (d2 x0 x1)))) (e30 x1 x0).symm) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = (i1 (op (op (op x1 x1) (d2 x0 x1)) x1) (op (op x1 x1) (d2 x0 x1)))).trans ((e8 (op (op x1 x1) (d2 x0 x1)) x1) : (i1 (op (op (op x1 x1) (d2 x0 x1)) x1) (op (op x1 x1) (d2 x0 x1))) = x1))
  obtain ⟨d3, e63⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x1) x0) x1), fun x0 x1 => rfl⟩
  have e65 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e63 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op (op x1 x1) x0) x1) x1)).trans ((e31 x1 x0) : (d2 (op (op (op x1 x1) x0) x1) x1) = x0))
  have e100 : ∀ (x0 x2 : M), (op (op (i1 x0 x2) (i1 x0 x2)) (d2 x0 (i1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (op h h) (d2 x0 h)), (e58 x0 h)⟩) (op (op (i1 x0 x2) (i1 x0 x2)) (d2 x0 (i1 x0 x2))) x2 (e58 x0 (i1 x0 x2))
  obtain ⟨d4, e101⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x0) (d2 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e102 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = (d4 x0 x1) := fun x0 x1 => ((e101 x0 x1).symm : (op (op x0 x0) (d2 x1 x0)) = (d4 x0 x1))
  have e103 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e101 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (op (op x1 x1) (d2 x0 x1)))).trans ((e58 x0 x1) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1))
  have e104 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e101 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (op (op (i1 x0 x1) (i1 x0 x1)) (d2 x0 (i1 x0 x1)))).trans ((e100 x0 x1) : (op (op (i1 x0 x1) (i1 x0 x1)) (d2 x0 (i1 x0 x1))) = x1))
  have e106 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e103 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i1 x1 (d4 x0 x1)))).trans ((e7 (d4 x0 x1) x1) : (op (d4 x0 x1) (i1 x1 (d4 x0 x1))) = x1))
  have e118 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d4 x0 (d3 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e65 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d2 (d3 x1 x0) x0))).trans ((e102 x0 (d3 x1 x0)) : (op (op x0 x0) (d2 (d3 x1 x0) x0)) = (d4 x0 (d3 x1 x0))))
  have e194 : ∀ (x0 x1 x2 : M), (d4 x0 (d3 (op (op x0 (op x0 x1)) (op x0 (op x2 x0))) x0)) = x2 := fun x0 x1 x2 => (((e118 x0 (op (op x0 (op x0 x1)) (op x0 (op x2 x0)))).symm : (d4 x0 (d3 (op (op x0 (op x0 x1)) (op x0 (op x2 x0))) x0)) = (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 (op x2 x0))))).trans ((e26 x0 x1 x2) : (op (op x0 x0) (op (op x0 (op x0 x1)) (op x0 (op x2 x0)))) = x2))
  have e195 : ∀ (x0 x1 x3 : M), (d3 (op (op x0 (op x0 x1)) (op x0 (op (d4 x0 x3) x0))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d3 (op (op x0 (op x0 x1)) (op x0 (op h x0))) x0), (e194 x0 x1 h)⟩) (d3 (op (op x0 (op x0 x1)) (op x0 (op (d4 x0 x3) x0))) x0) x3 (e194 x0 x1 (d4 x0 x3))
  obtain ⟨d5, e196⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 (op x1 x0)) (op x1 (op x0 x1))) x1) := ⟨fun x0 x1 => (d3 (op (op x1 (op x1 x0)) (op x1 (op x0 x1))) x1), fun x0 x1 => rfl⟩
  have e198 : ∀ (x0 x1 : M), (d4 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e196 x1 x0)) : (d4 x0 (d5 x1 x0)) = (d4 x0 (d3 (op (op x0 (op x0 x1)) (op x0 (op x1 x0))) x0))).trans ((e194 x0 x1 x1) : (d4 x0 (d3 (op (op x0 (op x0 x1)) (op x0 (op x1 x0))) x0)) = x1))
  have e199 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e196 (d4 x0 x1) x0) : (d5 (d4 x0 x1) x0) = (d3 (op (op x0 (op x0 (d4 x0 x1))) (op x0 (op (d4 x0 x1) x0))) x0)).trans ((e195 x0 (d4 x0 x1) x1) : (d3 (op (op x0 (op x0 (d4 x0 x1))) (op x0 (op (d4 x0 x1) x0))) x0) = x1))
  have e200 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x0 x1)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op (op x0 (op x0 x1)) (op x0 h)) x0)) (e106 x0 x2).symm) : (d3 (op (op x0 (op x0 x1)) (op x0 x2)) x0) = (d3 (op (op x0 (op x0 x1)) (op x0 (op (d4 x0 x2) x0))) x0)).trans ((e195 x0 x1 x2) : (d3 (op (op x0 (op x0 x1)) (op x0 (op (d4 x0 x2) x0))) x0) = x2))
  have e231 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e198 x1 x0).symm) : (op x0 x1) = (op (d4 x1 (d5 x0 x1)) x1)).trans ((e106 x1 (d5 x0 x1)) : (op (d4 x1 (d5 x0 x1)) x1) = (d5 x0 x1)))
  have e236 : ∀ (x0 x1 : M), (d5 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (i1 x1 x0))) (e104 x1 x0).symm) : (d5 x0 (i1 x1 x0)) = (d5 (d4 (i1 x1 x0) x1) (i1 x1 x0))).trans ((e199 (i1 x1 x0) x1) : (d5 (d4 (i1 x1 x0) x1) (i1 x1 x0)) = x1))
  have e278 : ∀ (x0 x1 x2 : M), (d3 (d5 (d5 x0 (d5 x0 x1)) (d5 x0 x2)) x0) = x2 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d3 h x0)) (e231 (d5 x0 (d5 x0 x1)) (d5 x0 x2)).symm) : (d3 (d5 (d5 x0 (d5 x0 x1)) (d5 x0 x2)) x0) = (d3 (op (d5 x0 (d5 x0 x1)) (d5 x0 x2)) x0)).trans ((congrArg (fun (h : M) => (d3 (op (d5 x0 (d5 x0 x1)) h) x0)) (e231 x0 x2).symm) : (d3 (op (d5 x0 (d5 x0 x1)) (d5 x0 x2)) x0) = (d3 (op (d5 x0 (d5 x0 x1)) (op x0 x2)) x0))).trans ((congrArg (fun (h : M) => (d3 (op h (op x0 x2)) x0)) (e231 x0 (d5 x0 x1)).symm) : (d3 (op (d5 x0 (d5 x0 x1)) (op x0 x2)) x0) = (d3 (op (op x0 (d5 x0 x1)) (op x0 x2)) x0))).trans ((congrArg (fun (h : M) => (d3 (op (op x0 h) (op x0 x2)) x0)) (e231 x0 x1).symm) : (d3 (op (op x0 (d5 x0 x1)) (op x0 x2)) x0) = (d3 (op (op x0 (op x0 x1)) (op x0 x2)) x0))).trans ((e200 x0 x1 x2) : (d3 (op (op x0 (op x0 x1)) (op x0 x2)) x0) = x2))
  have e292 : ∀ (x0 x1 x2 : M), (d3 (d5 (d5 x0 x1) (d5 x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d5 (d5 x0 h) (d5 x0 x2)) x0)) (e236 x0 x1).symm) : (d3 (d5 (d5 x0 x1) (d5 x0 x2)) x0) = (d3 (d5 (d5 x0 (d5 x0 (i1 x1 x0))) (d5 x0 x2)) x0)).trans ((e278 x0 (i1 x1 x0) x2) : (d3 (d5 (d5 x0 (d5 x0 (i1 x1 x0))) (d5 x0 x2)) x0) = x2))
  have e476 : ∀ (x0 x1 x2 : M), (d3 (d5 x0 (d5 x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d5 h (d5 x1 x2)) x1)) (e236 x1 x0).symm) : (d3 (d5 x0 (d5 x1 x2)) x1) = (d3 (d5 (d5 x1 (i1 x0 x1)) (d5 x1 x2)) x1)).trans ((e292 x1 (i1 x0 x1) x2) : (d3 (d5 (d5 x1 (i1 x0 x1)) (d5 x1 x2)) x1) = x2))
  have e500 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1)) (e199 (d5 x1 x2) x0).symm) : (d3 x0 x1) = (d3 (d5 (d4 (d5 x1 x2) x0) (d5 x1 x2)) x1)).trans ((e476 (d4 (d5 x1 x2) x0) x1 x2) : (d3 (d5 (d4 (d5 x1 x2) x0) (d5 x1 x2)) x1) = x2))
  intro ua ub
  exact (e500 ua ua ua).symm.trans (e500 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 x2)) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

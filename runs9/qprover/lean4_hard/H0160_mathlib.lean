import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) x1) (op (op x0 x1) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) x1) (op (op x0 x1) (op (op x2 x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x0) (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) x0) (op (op x1 x0) (op (op x2 x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 c910) c910) (op (op c900 c910) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 c910) c910) (op h (op (op c900 c910) c910)))) s2_4) : (op (op (op c910 c910) c910) (op (op c900 c910) (op (op c900 c910) c910))) = (op (op (op c910 c910) c910) (op (op c901 c910) (op (op c900 c910) c910))))).trans ((s2_3 c910 c901 c900) : (op (op (op c910 c910) c910) (op (op c901 c910) (op (op c900 c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x0) (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) x0) (op (op x1 x0) (op (op x2 x0) x0))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) x0) x3) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) x0) h)) (fun (h : M) => ⟨(op (op h x0) (op (op x2 x0) x0)), (e4 x0 h x2)⟩) (op (op (op (op (op x0 x0) x0) x3) x0) (op (op x2 x0) x0)) x3 (e4 x0 (op (op (op x0 x0) x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (d1 (op (op (op x0 x0) x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op (op x0 x0) x0) x1) x0) : (d1 (op (op (op x0 x0) x0) x1) x0) = (op (op (op (op (op x0 x0) x0) x1) x0) (op (op (op (op (op x0 x0) x0) x1) x0) x0))).trans ((e9 x0 (op (op (op x0 x0) x0) x1) x1) : (op (op (op (op (op x0 x0) x0) x1) x0) (op (op (op (op (op x0 x0) x0) x1) x0) x0)) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op (op (op x0 x0) x0) x1) x0) (op (op x2 x0) x0)) = x1)
  obtain ⟨d2, e25⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 x1) x1) x0), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e25 x1 x0).symm : (op (op (op x0 x0) x0) x1) = (d2 x1 x0))
  have e27 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e25 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op (op x1 x1) x1) x0) x1)).trans ((e13 x1 x0) : (d1 (op (op (op x1 x1) x1) x0) x1) = x0))
  have e109 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op (op x2 x1) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op (op x2 x1) x1))) (e26 x1 x0).symm) : (op (op (d2 x0 x1) x1) (op (op x2 x1) x1)) = (op (op (op (op (op x1 x1) x1) x0) x1) (op (op x2 x1) x1))).trans ((e14 x1 x0 x2) : (op (op (op (op (op x1 x1) x1) x0) x1) (op (op x2 x1) x1)) = x0))
  have e110 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 (op (op x2 x1) x1)) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op (op x2 x1) x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e109 h x1 x2)⟩) (op (d2 (op x3 (op (op x2 x1) x1)) x1) x1) x3 (e109 (op x3 (op (op x2 x1) x1)) x1 x2)
  have e111 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 (op (op x1 x2) x2)) x2) x2) = x0 := fun x0 x1 x2 => ((e110 x2 x1 x0) : (op (d2 (op x0 (op (op x1 x2) x2)) x2) x2) = x0)
  have e114 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) (op h x1))) (e5 x2 x1).symm) : (op (op (d2 x0 x1) x1) (op x2 x1)) = (op (op (d2 x0 x1) x1) (op (op (i1 x2 x1) x1) x1))).trans ((e109 x0 x1 (i1 x2 x1)) : (op (op (d2 x0 x1) x1) (op (op (i1 x2 x1) x1) x1)) = x0))
  obtain ⟨d3, e130⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e131 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x1)) = (d3 x0 x1) := fun x0 x1 => ((e130 x0 x1).symm : (op x0 (op (op x0 x1) x1)) = (d3 x0 x1))
  have e132 : ∀ (x0 x1 : M), (op (d2 (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h x1) x1)) (e130 x0 x1)) : (op (d2 (d3 x0 x1) x1) x1) = (op (d2 (op x0 (op (op x0 x1) x1)) x1) x1)).trans ((e111 x0 x0 x1) : (op (d2 (op x0 (op (op x0 x1) x1)) x1) x1) = x0))
  have e156 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e6 (d2 (d3 x0 x1) x1) x1).symm : (d2 (d3 x0 x1) x1) = (i1 (op (d2 (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e132 x0 x1)) : (i1 (op (d2 (d3 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e265 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) h)) (e5 x2 x1).symm) : (op (op (d2 x0 x1) x1) x2) = (op (op (d2 x0 x1) x1) (op (i1 x2 x1) x1))).trans ((e114 x0 x1 (i1 x2 x1)) : (op (op (d2 x0 x1) x1) (op (i1 x2 x1) x1)) = x0))
  have e287 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (d2 h x1) x1), (e265 h x1 x2)⟩) (op (d2 (op x3 x2) x1) x1) x3 (e265 (op x3 x2) x1 x2)
  obtain ⟨d4, e288⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (d2 x0 x0) x0) := ⟨fun x0 => (op (d2 x0 x0) x0), fun x0 => rfl⟩
  have e290 : ∀ (x0 x1 : M), (op (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e288 x0)) : (op (d4 x0) x1) = (op (op (d2 x0 x0) x0) x1)).trans ((e265 x0 x0 x1) : (op (op (d2 x0 x0) x0) x1) = x0))
  have e291 : ∀ (x0 x1 : M), (d4 (op x0 x1)) = x0 := fun x0 x1 => (((e288 (op x0 x1)) : (d4 (op x0 x1)) = (op (d2 (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((e287 (op x0 x1) x1 x0) : (op (d2 (op x0 x1) (op x0 x1)) (op x0 x1)) = x0))
  have e308 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e290 x0 x1).symm) : (i1 x0 x1) = (i1 (op (d4 x0) x1) x1)).trans ((e6 (d4 x0) x1) : (i1 (op (d4 x0) x1) x1) = (d4 x0)))
  have e314 : ∀ (x0 x1 : M), (d3 (d4 x0) x1) = x0 := fun x0 x1 => (((e131 (d4 x0) x1).symm : (d3 (d4 x0) x1) = (op (d4 x0) (op (op (d4 x0) x1) x1))).trans ((e290 x0 (op (op (d4 x0) x1) x1)) : (op (d4 x0) (op (op (d4 x0) x1) x1)) = x0))
  have e325 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e291 x0 x2).symm) : (op x0 x1) = (op (d4 (op x0 x2)) x1)).trans ((e290 (op x0 x2) x1) : (op (d4 (op x0 x2)) x1) = (op x0 x2)))
  have e367 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 (d4 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e314 x0 x1).symm) : (d2 x0 x1) = (d2 (d3 (d4 x0) x1) x1)).trans ((e156 (d4 x0) x1) : (d2 (d3 (d4 x0) x1) x1) = (i1 (d4 x0) x1))).trans ((e308 (d4 x0) x1) : (i1 (d4 x0) x1) = (d4 (d4 x0))))
  have e383 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e26 x1 x0).symm : (d2 x0 x1) = (op (op (op x1 x1) x1) x0)).trans ((e325 (op (op x1 x1) x1) x0 x2) : (op (op (op x1 x1) x1) x0) = (op (op (op x1 x1) x1) x2))).trans ((e26 x1 x2) : (op (op (op x1 x1) x1) x2) = (d2 x2 x1)))
  have e395 : ∀ (x0 x1 : M), (d1 (d4 (d4 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e367 x0 x1).symm) : (d1 (d4 (d4 x0)) x1) = (d1 (d2 x0 x1) x1)).trans ((e27 x0 x1) : (d1 (d2 x0 x1) x1) = x0))
  have e411 : ∀ (x0 x1 : M), (d4 (d4 x0)) = (d4 (d4 x1)) := fun x0 x1 => ((((e367 x0 x0).symm : (d4 (d4 x0)) = (d2 x0 x0)).trans ((e383 x0 x0 x1) : (d2 x0 x0) = (d2 x1 x0))).trans ((e367 x1 x0) : (d2 x1 x0) = (d4 (d4 x1))))
  have e414 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e395 x0 x0).symm : x0 = (d1 (d4 (d4 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e411 x1 x0).symm) : (d1 (d4 (d4 x0)) x0) = (d1 (d4 (d4 x1)) x0))).trans ((e395 x1 x0) : (d1 (d4 (d4 x1)) x0) = x1))
  intro ua ub
  exact (e414 ua ua).symm.trans (e414 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) x1) (op (op x0 x1) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

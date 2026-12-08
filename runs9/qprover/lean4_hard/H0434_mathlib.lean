import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x0)) (op x1 x0)) (op x1 x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x0)) (op x1 x0)) (op x1 x1)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x2)) (op x0 x0)) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) (op c910 c900)) (op c910 c900)) (op c910 c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) h) (op c910 c900)) (op c910 c910)) c910)) s2_4) : (op (op (op (op (op c910 c900) (op c910 c900)) (op c910 c900)) (op c910 c910)) c910) = (op (op (op (op (op c910 c900) (op c910 c901)) (op c910 c900)) (op c910 c910)) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) (op c910 c901)) h) (op c910 c910)) c910)) s2_4) : (op (op (op (op (op c910 c900) (op c910 c901)) (op c910 c900)) (op c910 c910)) c910) = (op (op (op (op (op c910 c900) (op c910 c901)) (op c910 c901)) (op c910 c910)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 c900) (op c910 c901)) (op c910 c901)) (op c910 c910)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x2)) (op x0 x0)) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e24 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x1)) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x1))) (e15 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (op x0 x1)) = (i1 (op (op x0 x1) (op x0 x2)) (op x0 x1))).trans ((e8 (op x0 x1) (op x0 x2)) : (i1 (op (op x0 x1) (op x0 x2)) (op x0 x1)) = (op x0 x2)))
  have e65 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x0 x2)) (op x0 x0)) x0)) (e15 x0 x1 x2).symm) : (op (op (op (d1 x0 x1 x2) (op x0 x2)) (op x0 x0)) x0) = (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x2)) (op x0 x0)) x0)).trans ((e6 x0 x1 x2) : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x2)) (op x0 x0)) x0) = x2))
  have e72 : ∀ (x0 x1 x3 : M), (op (d1 x0 x1 (op (op x3 (op x0 x0)) x0)) (op x0 (op (op x3 (op x0 x0)) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h (op x0 x0)) x0)) (fun (h : M) => ⟨(op (d1 x0 x1 h) (op x0 h)), (e65 x0 x1 h)⟩) (op (d1 x0 x1 (op (op x3 (op x0 x0)) x0)) (op x0 (op (op x3 (op x0 x0)) x0))) x3 (e65 x0 x1 (op (op x3 (op x0 x0)) x0))
  obtain ⟨d3, e73⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x1 x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x1 x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e74 : ∀ (x0 x1 : M), (op (d1 x0 x1 x1) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e73 x1 x0).symm : (op (d1 x0 x1 x1) (op x0 x1)) = (d3 x1 x0))
  have e75 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) x1)) (e73 x0 x1)) : (op (op (d3 x0 x1) (op x1 x1)) x1) = (op (op (op (d1 x1 x0 x0) (op x1 x0)) (op x1 x1)) x1)).trans ((e65 x1 x0 x0) : (op (op (op (d1 x1 x0 x0) (op x1 x0)) (op x1 x1)) x1) = x0))
  have e76 : ∀ (x0 x1 : M), (d3 (op (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => (((e73 (op (op x0 (op x1 x1)) x1) x1) : (d3 (op (op x0 (op x1 x1)) x1) x1) = (op (d1 x1 (op (op x0 (op x1 x1)) x1) (op (op x0 (op x1 x1)) x1)) (op x1 (op (op x0 (op x1 x1)) x1)))).trans ((e72 x1 (op (op x0 (op x1 x1)) x1) x0) : (op (d1 x1 (op (op x0 (op x1 x1)) x1) (op (op x0 (op x1 x1)) x1)) (op x1 (op (op x0 (op x1 x1)) x1))) = x0))
  have e117 : ∀ (x0 x1 : M), (i1 x0 (op (d3 x0 x1) (op x1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (d3 x0 x1) (op x1 x1)))) (e75 x0 x1).symm) : (i1 x0 (op (d3 x0 x1) (op x1 x1))) = (i1 (op (op (d3 x0 x1) (op x1 x1)) x1) (op (d3 x0 x1) (op x1 x1)))).trans ((e8 (op (d3 x0 x1) (op x1 x1)) x1) : (i1 (op (op (d3 x0 x1) (op x1 x1)) x1) (op (d3 x0 x1) (op x1 x1))) = x1))
  obtain ⟨d4, e133⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e135 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e133 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x0 (op x1 x1)) x1) x1)).trans ((e76 x0 x1) : (d3 (op (op x0 (op x1 x1)) x1) x1) = x0))
  have e141 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) (op x0 x2)) = (d3 x2 x0) := fun x0 x1 x2 => (((e76 (op (d1 x0 x1 x2) (op x0 x2)) x0).symm : (op (d1 x0 x1 x2) (op x0 x2)) = (d3 (op (op (op (d1 x0 x1 x2) (op x0 x2)) (op x0 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e65 x0 x1 x2)) : (d3 (op (op (op (d1 x0 x1 x2) (op x0 x2)) (op x0 x0)) x0) x0) = (d3 x2 x0)))
  have e211 : ∀ (x0 x2 : M), (op (d3 x0 (i1 x0 x2)) (op (i1 x0 x2) (i1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (d3 x0 h) (op h h)), (e117 x0 h)⟩) (op (d3 x0 (i1 x0 x2)) (op (i1 x0 x2) (i1 x0 x2))) x2 (e117 x0 (i1 x0 x2))
  obtain ⟨d5, e212⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d3 x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (op (d3 x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e213 : ∀ (x0 x1 : M), (op (d3 x0 x1) (op x1 x1)) = (d5 x1 x0) := fun x0 x1 => ((e212 x1 x0).symm : (op (d3 x0 x1) (op x1 x1)) = (d5 x1 x0))
  have e215 : ∀ (x0 x1 : M), (d5 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e212 (i1 x0 x1) x0) : (d5 (i1 x0 x1) x0) = (op (d3 x0 (i1 x0 x1)) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e211 x0 x1) : (op (d3 x0 (i1 x0 x1)) (op (i1 x0 x1) (i1 x0 x1))) = x1))
  have e237 : ∀ (x0 x1 : M), (d5 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x1 x0))) (e8 x1 x0).symm) : (d5 x0 (op x1 x0)) = (d5 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e215 (op x1 x0) x1) : (d5 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e238 : ∀ (x0 x1 x2 : M), (d5 (op x0 x1) (d1 x0 x2 x1)) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h (d1 x0 x2 x1))) (e24 x0 x2 x1).symm) : (d5 (op x0 x1) (d1 x0 x2 x1)) = (d5 (i1 (d1 x0 x2 x1) (op x0 x2)) (d1 x0 x2 x1))).trans ((e215 (d1 x0 x2 x1) (op x0 x2)) : (d5 (i1 (d1 x0 x2 x1) (op x0 x2)) (d1 x0 x2 x1)) = (op x0 x2)))
  have e254 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x1 (d4 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e135 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d3 (d4 x0 x1) x1) (op x1 x1))).trans ((e213 (d4 x0 x1) x1) : (op (d3 (d4 x0 x1) x1) (op x1 x1)) = (d5 x1 (d4 x0 x1))))
  have e264 : ∀ (x0 x1 : M), (d5 (op x0 x1) (d3 x1 x0)) = (d1 x0 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op x0 x1) h)) (e74 x0 x1).symm) : (d5 (op x0 x1) (d3 x1 x0)) = (d5 (op x0 x1) (op (d1 x0 x1 x1) (op x0 x1)))).trans ((e237 (op x0 x1) (d1 x0 x1 x1)) : (d5 (op x0 x1) (op (d1 x0 x1 x1) (op x0 x1))) = (d1 x0 x1 x1)))
  have e265 : ∀ (x0 x1 : M), (d5 (op x0 x0) (d5 x0 x1)) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op x0 x0) h)) (e213 x1 x0).symm) : (d5 (op x0 x0) (d5 x0 x1)) = (d5 (op x0 x0) (op (d3 x1 x0) (op x0 x0)))).trans ((e237 (op x0 x0) (d3 x1 x0)) : (d5 (op x0 x0) (op (d3 x1 x0) (op x0 x0))) = (d3 x1 x0)))
  have e698 : ∀ (x0 x1 : M), (d5 x0 (d4 (d1 x0 x1 x0) x0)) = (d3 x0 x0) := fun x0 x1 => (((e254 (d1 x0 x1 x0) x0).symm : (d5 x0 (d4 (d1 x0 x1 x0) x0)) = (op (d1 x0 x1 x0) (op x0 x0))).trans ((e141 x0 x1 x0) : (op (d1 x0 x1 x0) (op x0 x0)) = (d3 x0 x0)))
  have e937 : ∀ (x0 x1 : M), (d1 x0 x0 x0) = (d1 x0 x1 x0) := fun x0 x1 => (((((e264 x0 x0).symm : (d1 x0 x0 x0) = (d5 (op x0 x0) (d3 x0 x0))).trans ((congrArg (fun (h : M) => (d5 (op x0 x0) h)) (e698 x0 x1).symm) : (d5 (op x0 x0) (d3 x0 x0)) = (d5 (op x0 x0) (d5 x0 (d4 (d1 x0 x1 x0) x0))))).trans ((e265 x0 (d4 (d1 x0 x1 x0) x0)) : (d5 (op x0 x0) (d5 x0 (d4 (d1 x0 x1 x0) x0))) = (d3 (d4 (d1 x0 x1 x0) x0) x0))).trans ((e135 (d1 x0 x1 x0) x0) : (d3 (d4 (d1 x0 x1 x0) x0) x0) = (d1 x0 x1 x0)))
  have e955 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e238 x0 x0 x0).symm : (op x0 x0) = (d5 (op x0 x0) (d1 x0 x0 x0))).trans ((congrArg (fun (h : M) => (d5 (op x0 x0) h)) (e937 x0 x1)) : (d5 (op x0 x0) (d1 x0 x0 x0)) = (d5 (op x0 x0) (d1 x0 x1 x0)))).trans ((e238 x0 x0 x1) : (d5 (op x0 x0) (d1 x0 x1 x0)) = (op x0 x1)))
  have e958 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e955 x0 (i1 x1 x0)) : (op x0 x0) = (op x0 (i1 x1 x0))).trans ((e7 x0 x1) : (op x0 (i1 x1 x0)) = x1))
  intro ua ub
  exact (e958 ua ua).symm.trans (e958 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op x0 x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op x0 x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

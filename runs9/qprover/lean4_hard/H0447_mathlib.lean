import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op x0 x1) x0) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op x0 x1) x0) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op x2 x0) x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op x2 x0) x2) x0)) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op c900 c910)) (op (op (op c900 c910) c900) c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op c900 c910)) (op h c910))) s2_4) : (op (op c910 (op c900 c910)) (op (op (op c900 c910) c900) c910)) = (op (op c910 (op c900 c910)) (op (op (op c901 c910) c901) c910)))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op c900 c910)) (op (op (op c901 c910) c901) c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op x2 x0) x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op x2 x0) x2) x0)) = x2)
  have e5 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op (op (op x0 (op x1 x0)) x3) x0) (op (op x0 (op x1 x0)) x3)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 (op x1 x0)) h)) (fun (h : M) => ⟨(op (op (op h x0) h) x0), (e4 x0 x1 h)⟩) (op (op (op (op (op x0 (op x1 x0)) x3) x0) (op (op x0 (op x1 x0)) x3)) x0) x3 (e4 x0 x1 (op (op x0 (op x1 x0)) x3))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x1), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (d1 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op (op (op x0 x1) x0) x1) = (d1 x0 x1))
  have e12 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e10 x2 x0)) : (op (op x0 (op x1 x0)) (d1 x2 x0)) = (op (op x0 (op x1 x0)) (op (op (op x2 x0) x2) x0))).trans ((e4 x0 x1 x2) : (op (op x0 (op x1 x0)) (op (op (op x2 x0) x2) x0)) = x2))
  have e13 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 (op x1 x0)) x2) x0) = x2 := fun x0 x1 x2 => (((e10 (op (op x0 (op x1 x0)) x2) x0) : (d1 (op (op x0 (op x1 x0)) x2) x0) = (op (op (op (op (op x0 (op x1 x0)) x2) x0) (op (op x0 (op x1 x0)) x2)) x0)).trans ((e9 x0 x1 x2) : (op (op (op (op (op x0 (op x1 x0)) x2) x0) (op (op x0 (op x1 x0)) x2)) x0) = x2))
  obtain ⟨d2, e31⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e33 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e31 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op x1 (op x0 x1)) x0) x1)).trans ((e13 x1 x0 x0) : (d1 (op (op x1 (op x0 x1)) x0) x1) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) x2) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e33 x2 x0).symm) : (op (op x0 (op x1 x0)) x2) = (op (op x0 (op x1 x0)) (d1 (d2 x2 x0) x0))).trans ((e12 x0 x1 (d2 x2 x0)) : (op (op x0 (op x1 x0)) (d1 (d2 x2 x0) x0)) = (d2 x2 x0)))
  have e43 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e11 (i1 x0 x1) x1).symm : (d1 (i1 x0 x1) x1) = (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e5 x0 x1)) : (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) x1) = (op x0 x1)))
  have e46 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0)) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (d1 x2 x0))) (e11 x1 x0).symm) : (op (op x0 (d1 x1 x0)) (d1 x2 x0)) = (op (op x0 (op (op (op x1 x0) x1) x0)) (d1 x2 x0))).trans ((e12 x0 (op (op x1 x0) x1) x2) : (op (op x0 (op (op (op x1 x0) x1) x0)) (d1 x2 x0)) = x2))
  have e63 : ∀ (x0 x1 : M), (i1 (d2 x0 x0) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x1 x0))) (e40 x0 x1 x0).symm) : (i1 (d2 x0 x0) (op x1 x0)) = (i1 (op (op x0 (op x1 x0)) x0) (op x1 x0))).trans ((e6 x0 (op x1 x0)) : (i1 (op (op x0 (op x1 x0)) x0) (op x1 x0)) = x0))
  have e74 : ∀ (x0 x1 : M), (i1 (d2 x0 x0) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d2 x0 x0) h)) (e11 x1 x0).symm) : (i1 (d2 x0 x0) (d1 x1 x0)) = (i1 (d2 x0 x0) (op (op (op x1 x0) x1) x0))).trans ((e63 x0 (op (op x1 x0) x1)) : (i1 (d2 x0 x0) (op (op (op x1 x0) x1) x0)) = x0))
  have e77 : ∀ (x0 x1 : M), (i1 (d2 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d2 x0 x0) h)) (e33 x1 x0).symm) : (i1 (d2 x0 x0) x1) = (i1 (d2 x0 x0) (d1 (d2 x1 x0) x0))).trans ((e74 x0 (d2 x1 x0)) : (i1 (d2 x0 x0) (d1 (d2 x1 x0) x0)) = x0))
  have e82 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = (d1 x0 x1) := fun x0 x1 => (((e43 (d2 x0 x0) x1).symm : (op (d2 x0 x0) x1) = (d1 (i1 (d2 x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e77 x0 x1)) : (d1 (i1 (d2 x0 x0) x1) x1) = (d1 x0 x1)))
  have e98 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (d1 x2 x0))) (e33 x1 x0).symm) : (op (op x0 x1) (d1 x2 x0)) = (op (op x0 (d1 (d2 x1 x0) x0)) (d1 x2 x0))).trans ((e46 x0 (d2 x1 x0) x2) : (op (op x0 (d1 (d2 x1 x0) x0)) (d1 x2 x0)) = x2))
  have e115 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 (op x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d1 x1 (op x2 x3)))) (e98 x2 x3 x0).symm) : (op x0 (d1 x1 (op x2 x3))) = (op (op (op x2 x3) (d1 x0 x2)) (d1 x1 (op x2 x3)))).trans ((e98 (op x2 x3) (d1 x0 x2) x1) : (op (op (op x2 x3) (d1 x0 x2)) (d1 x1 (op x2 x3))) = x1))
  obtain ⟨d3, e133⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d1 x0 (op x0 x0)) := ⟨fun x0 => (d1 x0 (op x0 x0)), fun x0 => rfl⟩
  have e135 : ∀ (x0 x1 : M), (op x0 (d3 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e133 x1)) : (op x0 (d3 x1)) = (op x0 (d1 x1 (op x1 x1)))).trans ((e115 x0 x1 x1 x1) : (op x0 (d1 x1 (op x1 x1))) = x1))
  have e149 : ∀ (x0 x1 : M), (d1 x0 (d3 x1)) = x1 := fun x0 x1 => (((e82 x0 (d3 x1)).symm : (d1 x0 (d3 x1)) = (op (d2 x0 x0) (d3 x1))).trans ((e135 (d2 x0 x0) x1) : (op (d2 x0 x0) (d3 x1)) = x1))
  have e164 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e33 x0 (d3 x1)).symm : x0 = (d1 (d2 x0 (d3 x1)) (d3 x1))).trans ((e149 (d2 x0 (d3 x1)) x1) : (d1 (d2 x0 (d3 x1)) (d3 x1)) = x1))
  intro ua ub
  exact (e164 ua ua).symm.trans (e164 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op x0 x1) x0) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

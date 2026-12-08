import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 x0) (op x0 x1)) x0) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 x0) (op x0 x1)) x0) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c900 c900) (op c900 c910)) c900) = (op (op (op c901 c901) (op c901 c910)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op (op x2 x2) (op x2 x0)) x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op (op x2 x2) (op x2 x0)) x2) x0)) = x2)
    have s2_4 : (op (op (op c900 c900) (op c900 c910)) c900) = (op (op (op c901 c901) (op c901 c910)) c901) := (hyp : (op (op (op c900 c900) (op c900 c910)) c900) = (op (op (op c901 c901) (op c901 c910)) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op c900 c910)) (op (op (op (op c900 c900) (op c900 c910)) c900) c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op c900 c910)) (op h c910))) s2_4) : (op (op c910 (op c900 c910)) (op (op (op (op c900 c900) (op c900 c910)) c900) c910)) = (op (op c910 (op c900 c910)) (op (op (op (op c901 c901) (op c901 c910)) c901) c910)))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op c900 c910)) (op (op (op (op c901 c901) (op c901 c910)) c901) c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x0) (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x0) (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x0) (op x0 x1)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op x0 x0) (op x0 x1)) x0) x1) x0 (e2 x1 (op (op (op x0 x0) (op x0 x1)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op (op x2 x2) (op x2 x0)) x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op (op x2 x2) (op x2 x0)) x2) x0)) = x2)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x0) (op x0 x1)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op (op x0 x0) (op x0 x1)) x0) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op (op h h) (op h x1)) h), (e6 h x1)⟩) (op (op (op (i1 x2 x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) (i1 x2 x1)) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op (op x0 x0) (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op (op x0 x0) (op x0 x1)) x0) = (d1 x0 x1))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) (i1 x0 x1))).trans ((e7 x1 x0) : (op (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) (i1 x0 x1)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (d1 x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) (op h x0))) (e9 x2 x0).symm) : (op (op x0 (op x1 x0)) (op (d1 x2 x0) x0)) = (op (op x0 (op x1 x0)) (op (op (op (op x2 x2) (op x2 x0)) x2) x0))).trans ((e4 x0 x1 x2) : (op (op x0 (op x1 x0)) (op (op (op (op x2 x2) (op x2 x0)) x2) x0)) = x2))
  have e16 : ∀ (x0 x1 x3 : M), (op (d1 (op (op x0 (op x1 x0)) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 (op x1 x0)) h)) (fun (h : M) => ⟨(op (d1 h x0) x0), (e15 x0 x1 h)⟩) (op (d1 (op (op x0 (op x1 x0)) x3) x0) x0) x3 (e15 x0 x1 (op (op x0 (op x1 x0)) x3))
  have e17 : ∀ (x0 x1 x2 : M), (op (d1 (op (op x0 (op x1 x0)) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e16 x0 x1 x2) : (op (d1 (op (op x0 (op x1 x0)) x2) x0) x0) = x2)
  have e24 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x0)) (op (d1 x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (d1 h x0) x0)) (fun (h : M) => ⟨(op (op x0 (op x1 x0)) h), (e17 x0 x1 h)⟩) (op (op x0 (op x1 x0)) (op (d1 x3 x0) x0)) x3 (e17 x0 x1 (op (d1 x3 x0) x0))
  obtain ⟨d2, e25⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (d1 (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h x1) x1)) (e25 x0 x1)) : (op (d1 (d2 x0 x1) x1) x1) = (op (d1 (op (op x1 (op x0 x1)) x0) x1) x1)).trans ((e17 x1 x0 x0) : (op (d1 (op (op x1 (op x0 x1)) x0) x1) x1) = x0))
  have e28 : ∀ (x0 x1 : M), (d2 (op (d1 x0 x1) x1) x1) = x0 := fun x0 x1 => (((e25 (op (d1 x0 x1) x1) x1) : (d2 (op (d1 x0 x1) x1) x1) = (op (op x1 (op (op (d1 x0 x1) x1) x1)) (op (d1 x0 x1) x1))).trans ((e24 x1 (op (d1 x0 x1) x1) x0) : (op (op x1 (op (op (d1 x0 x1) x1) x1)) (op (d1 x0 x1) x1)) = x0))
  have e33 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (d1 x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (d1 x2 x0) x0))) (e17 x0 x0 x1).symm) : (op (op x0 x1) (op (d1 x2 x0) x0)) = (op (op x0 (op (d1 (op (op x0 (op x0 x0)) x1) x0) x0)) (op (d1 x2 x0) x0))).trans ((e15 x0 (d1 (op (op x0 (op x0 x0)) x1) x0) x2) : (op (op x0 (op (d1 (op (op x0 (op x0 x0)) x1) x0) x0)) (op (d1 x2 x0) x0)) = x2))
  have e42 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e11 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (d1 (i1 x0 x1) x1) x1) x1)).trans ((e28 (i1 x0 x1) x1) : (d2 (op (d1 (i1 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e77 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e27 x2 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (d1 (d2 x2 x0) x0) x0))).trans ((e33 x0 x1 (d2 x2 x0)) : (op (op x0 x1) (op (d1 (d2 x2 x0) x0) x0)) = (d2 x2 x0)))
  have e85 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) x0) = (i1 (op x1 x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e77 x1 x2 x0).symm) : (d2 (d2 x0 x1) x0) = (d2 (op (op x1 x2) x0) x0)).trans ((e42 (op x1 x2) x0) : (d2 (op (op x1 x2) x0) x0) = (i1 (op x1 x2) x0)))
  have e86 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 x1) x2) = (d2 x2 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x2)) (e77 x1 x3 x0).symm) : (op (d2 x0 x1) x2) = (op (op (op x1 x3) x0) x2)).trans ((e77 (op x1 x3) x0 x2) : (op (op (op x1 x3) x0) x2) = (d2 x2 (op x1 x3))))
  have e92 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d2 (d2 x2 x0) x2) x2) := fun x0 x1 x2 => (((e11 (op x0 x1) x2).symm : (op x0 x1) = (d1 (i1 (op x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e85 x2 x0 x1).symm) : (d1 (i1 (op x0 x1) x2) x2) = (d1 (d2 (d2 x2 x0) x2) x2)))
  have e127 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((((e11 (d2 x0 x1) x0).symm : (d2 x0 x1) = (d1 (i1 (d2 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e42 (d2 x0 x1) x0).symm) : (d1 (i1 (d2 x0 x1) x0) x0) = (d1 (d2 (op (d2 x0 x1) x0) x0) x0))).trans ((congrArg (fun (h : M) => (d1 (d2 h x0) x0)) (e86 x0 x1 x0 x0)) : (d1 (d2 (op (d2 x0 x1) x0) x0) x0) = (d1 (d2 (d2 x0 (op x1 x0)) x0) x0))).trans ((e92 (op x1 x0) x2 x0).symm : (d1 (d2 (d2 x0 (op x1 x0)) x0) x0) = (op (op x1 x0) x2))).trans ((e77 x1 x0 x2) : (op (op x1 x0) x2) = (d2 x2 x1)))
  have e135 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e27 x0 x0).symm : x0 = (op (d1 (d2 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op (d1 h x0) x0)) (e127 x1 x0 x0).symm) : (op (d1 (d2 x0 x0) x0) x0) = (op (d1 (d2 x1 x0) x0) x0))).trans ((e27 x1 x0) : (op (d1 (d2 x1 x0) x0) x0) = x1))
  intro ua ub
  exact (e135 ua ua).symm.trans (e135 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 x0) (op x0 x1)) x0) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

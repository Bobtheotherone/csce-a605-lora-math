import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 (op x0 x1)) x0)) (op (op x1 (op x2 x0)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 (op x0 x1)) x0)) (op (op x1 (op x2 x0)) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 (op x1 x0)) x1)) (op (op x0 (op x2 x1)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x1 (op x1 x0)) x1)) (op (op x0 (op x2 x1)) x0)) = x1)
    have s2_4 : (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901) := (hyp : (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901))
    have s2_5 : ∀ (x0 : M), (op (op c910 (op (op c901 (op c901 c910)) c901)) (op (op c910 (op x0 c900)) c910)) = c900 := fun x0 => (((congrArg (fun (h : M) => (op (op c910 h) (op (op c910 (op x0 c900)) c910))) s2_4.symm) : (op (op c910 (op (op c901 (op c901 c910)) c901)) (op (op c910 (op x0 c900)) c910)) = (op (op c910 (op (op c900 (op c900 c910)) c900)) (op (op c910 (op x0 c900)) c910))).trans ((s2_3 c910 c900 x0) : (op (op c910 (op (op c900 (op c900 c910)) c900)) (op (op c910 (op x0 c900)) c910)) = c900))
    have s2_12 : c900 = c901 := ((((s2_5 (op c900 (op c900 c910))).symm : c900 = (op (op c910 (op (op c901 (op c901 c910)) c901)) (op (op c910 (op (op c900 (op c900 c910)) c900)) c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c901 (op c901 c910)) c901)) (op (op c910 h) c910))) s2_4) : (op (op c910 (op (op c901 (op c901 c910)) c901)) (op (op c910 (op (op c900 (op c900 c910)) c900)) c910)) = (op (op c910 (op (op c901 (op c901 c910)) c901)) (op (op c910 (op (op c901 (op c901 c910)) c901)) c910)))).trans ((s2_3 c910 c901 (op c901 (op c901 c910))) : (op (op c910 (op (op c901 (op c901 c910)) c901)) (op (op c910 (op (op c901 (op c901 c910)) c901)) c910)) = c901))
    exact (s2_12 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (i1 x2 x1) x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 x1)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x0 x1)) x0) x1) x0 (e2 x1 (op (op x0 (op x0 x1)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 (op x1 x0)) x1)) (op (op x0 (op x2 x1)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x1 (op x1 x0)) x1)) (op (op x0 (op x2 x1)) x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 x1)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x0 x1)) x0) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (i1 x2 x1) x1)) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h (op h x1)) h), (e6 h x1)⟩) (op (op (i1 x2 x1) (op (i1 x2 x1) x1)) (i1 x2 x1)) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 (op x0 x1)) x0) = (d1 x0 x1))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1))).trans ((e7 x1 x0) : (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0)) (op (op x0 (op x2 x1)) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op x0 (op x2 x1)) x0))) (e9 x1 x0).symm) : (op (op x0 (d1 x1 x0)) (op (op x0 (op x2 x1)) x0)) = (op (op x0 (op (op x1 (op x1 x0)) x1)) (op (op x0 (op x2 x1)) x0))).trans ((e4 x0 x1 x2) : (op (op x0 (op (op x1 (op x1 x0)) x1)) (op (op x0 (op x2 x1)) x0)) = x1))
  have e17 : ∀ (x0 x1 : M), (op (op x0 (d1 x1 x0)) (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (d1 x1 x0)) h)) (e9 x0 x1).symm) : (op (op x0 (d1 x1 x0)) (d1 x0 x1)) = (op (op x0 (d1 x1 x0)) (op (op x0 (op x0 x1)) x0))).trans ((e15 x0 x1 x0) : (op (op x0 (d1 x1 x0)) (op (op x0 (op x0 x1)) x0)) = x1))
  have e24 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (d1 x1 (i1 x0 x1))) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0 x1) (d1 x1 (i1 x0 x1))) h)) (e11 x0 x1).symm) : (op (op (i1 x0 x1) (d1 x1 (i1 x0 x1))) x0) = (op (op (i1 x0 x1) (d1 x1 (i1 x0 x1))) (d1 (i1 x0 x1) x1))).trans ((e17 (i1 x0 x1) x1) : (op (op (i1 x0 x1) (d1 x1 (i1 x0 x1))) (d1 (i1 x0 x1) x1)) = x1))
  have e33 : ∀ (x0 x2 : M), (op (i1 x0 (op x2 x0)) (d1 (op x2 x0) (i1 x0 (op x2 x0)))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (i1 x0 h) (d1 h (i1 x0 h))), (e24 x0 h)⟩) (op (i1 x0 (op x2 x0)) (d1 (op x2 x0) (i1 x0 (op x2 x0)))) x2 (e24 x0 (op x2 x0))
  obtain ⟨d2, e34⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i1 x1 x0) (d1 x0 (i1 x1 x0))) := ⟨fun x0 x1 => (op (i1 x1 x0) (d1 x0 (i1 x1 x0))), fun x0 x1 => rfl⟩
  have e36 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e34 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (i1 x1 x0) (d1 x0 (i1 x1 x0))) x1)).trans ((e24 x1 x0) : (op (op (i1 x1 x0) (d1 x0 (i1 x1 x0))) x1) = x0))
  have e37 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e34 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (i1 x1 (op x0 x1)) (d1 (op x0 x1) (i1 x1 (op x0 x1))))).trans ((e33 x1 x0) : (op (i1 x1 (op x0 x1)) (d1 (op x0 x1) (i1 x1 (op x0 x1)))) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0)) (op (op x0 x2) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (d1 x1 x0)) (op (op x0 h) x0))) (e24 x1 x2).symm) : (op (op x0 (d1 x1 x0)) (op (op x0 x2) x0)) = (op (op x0 (d1 x1 x0)) (op (op x0 (op (op (i1 x1 x2) (d1 x2 (i1 x1 x2))) x1)) x0))).trans ((e15 x0 x1 (op (i1 x1 x2) (d1 x2 (i1 x1 x2)))) : (op (op x0 (d1 x1 x0)) (op (op x0 (op (op (i1 x1 x2) (d1 x2 (i1 x1 x2))) x1)) x0)) = x1))
  have e47 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 (d1 x0 x1) x0) := fun x0 x1 => (((e37 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1)) : (d2 (op (op x0 (op x0 x1)) x0) x0) = (d2 (d1 x0 x1) x0)))
  have e76 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 (op (op x0 x2) x0)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op (op x0 x2) x0))) (fun (h : M) => ⟨(op x0 (d1 h x0)), (e40 x0 h x2)⟩) (op x0 (d1 (op x3 (op (op x0 x2) x0)) x0)) x3 (e40 x0 (op x3 (op (op x0 x2) x0)) x2)
  have e77 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 (op (op x0 x2) x0)) x0)) = x1 := fun x0 x1 x2 => ((e76 x0 x2 x1) : (op x0 (d1 (op x1 (op (op x0 x2) x0)) x0)) = x1)
  have e78 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) (op (op x0 x2) x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) (op (op x0 x2) x0))) (fun (h : M) => ⟨(d1 h x0), (e40 x0 h x2)⟩) (d1 (op (op x0 x3) (op (op x0 x2) x0)) x0) x3 (e40 x0 (op (op x0 x3) (op (op x0 x2) x0)) x2)
  have e79 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) (op (op x0 x2) x0)) x0) = x1 := fun x0 x1 x2 => ((e78 x0 x2 x1) : (d1 (op (op x0 x1) (op (op x0 x2) x0)) x0) = x1)
  have e89 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0)) (d1 x0 x2)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 (d1 x1 x0)) h)) (e36 (d1 x0 x2) x0).symm) : (op (op x0 (d1 x1 x0)) (d1 x0 x2)) = (op (op x0 (d1 x1 x0)) (op (d2 (d1 x0 x2) x0) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (d1 x1 x0)) (op h x0))) (e47 x0 x2).symm) : (op (op x0 (d1 x1 x0)) (op (d2 (d1 x0 x2) x0) x0)) = (op (op x0 (d1 x1 x0)) (op (op x0 (op x0 x2)) x0)))).trans ((e40 x0 x1 (op x0 x2)) : (op (op x0 (d1 x1 x0)) (op (op x0 (op x0 x2)) x0)) = x1))
  obtain ⟨d3, e95⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op x0 (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e97 : ∀ (x0 x1 : M), (op x0 (d1 (d3 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 h x0))) (e95 x1 x0)) : (op x0 (d1 (d3 x1 x0) x0)) = (op x0 (d1 (op x1 (op (op x0 x1) x0)) x0))).trans ((e77 x0 x1 x1) : (op x0 (d1 (op x1 (op (op x0 x1) x0)) x0)) = x1))
  have e111 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (d1 x1 x0)) (op h x0))) (e77 x0 x2 x0).symm) : (op (op x0 (d1 x1 x0)) (op x2 x0)) = (op (op x0 (d1 x1 x0)) (op (op x0 (d1 (op x2 (op (op x0 x0) x0)) x0)) x0))).trans ((e40 x0 x1 (d1 (op x2 (op (op x0 x0) x0)) x0)) : (op (op x0 (d1 x1 x0)) (op (op x0 (d1 (op x2 (op (op x0 x0) x0)) x0)) x0)) = x1))
  have e204 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 x2))) (e97 x1 x0).symm) : (op x0 (d1 x1 x2)) = (op (op x1 (d1 (d3 x0 x1) x1)) (d1 x1 x2))).trans ((e89 x1 (d3 x0 x1) x2) : (op (op x1 (d1 (d3 x0 x1) x1)) (d1 x1 x2)) = (d3 x0 x1)))
  have e300 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x0))) (e204 x0 x1 x0).symm) : (op (d3 x0 x1) (op x2 x0)) = (op (op x0 (d1 x1 x0)) (op x2 x0))).trans ((e111 x0 x1 x2) : (op (op x0 (d1 x1 x0)) (op x2 x0)) = x1))
  have e303 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e36 x2 x0).symm) : (op (d3 x0 x1) x2) = (op (d3 x0 x1) (op (d2 x2 x0) x0))).trans ((e300 x0 x1 (d2 x2 x0)) : (op (d3 x0 x1) (op (d2 x2 x0) x0)) = x1))
  have e339 : ∀ (x0 x1 x2 : M), (d1 (d2 (d1 x0 (d3 x1 x0)) x0) (d3 x1 x0)) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d1 h (d3 x1 x0))) (e47 x0 (d3 x1 x0)).symm) : (d1 (d2 (d1 x0 (d3 x1 x0)) x0) (d3 x1 x0)) = (d1 (op x0 (op x0 (d3 x1 x0))) (d3 x1 x0))).trans ((congrArg (fun (h : M) => (d1 (op x0 (op h (d3 x1 x0))) (d3 x1 x0))) (e303 x1 x0 x0).symm) : (d1 (op x0 (op x0 (d3 x1 x0))) (d3 x1 x0)) = (d1 (op x0 (op (op (d3 x1 x0) x0) (d3 x1 x0))) (d3 x1 x0)))).trans ((congrArg (fun (h : M) => (d1 (op h (op (op (d3 x1 x0) x0) (d3 x1 x0))) (d3 x1 x0))) (e303 x1 x0 x2).symm) : (d1 (op x0 (op (op (d3 x1 x0) x0) (d3 x1 x0))) (d3 x1 x0)) = (d1 (op (op (d3 x1 x0) x2) (op (op (d3 x1 x0) x0) (d3 x1 x0))) (d3 x1 x0)))).trans ((e79 (d3 x1 x0) x2 x0) : (d1 (op (op (d3 x1 x0) x2) (op (op (d3 x1 x0) x0) (d3 x1 x0))) (d3 x1 x0)) = x2))
  intro ua ub
  exact (e339 ua ua ua).symm.trans (e339 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 (op x0 x1)) x0)) (op (op x1 (op x2 x0)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

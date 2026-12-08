import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x1 x2) (op x0 x2)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op (op (op x1 x2) (op x0 x2)) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : ∀ (x0 : M), (op c910 (op (op (op c901 c910) c910) (op (op (op c900 x0) (op c910 x0)) c910))) = c900 := fun x0 => (((congrArg (fun (h : M) => (op c910 (op (op h c910) (op (op (op c900 x0) (op c910 x0)) c910)))) s2_4.symm) : (op c910 (op (op (op c901 c910) c910) (op (op (op c900 x0) (op c910 x0)) c910))) = (op c910 (op (op (op c900 c910) c910) (op (op (op c900 x0) (op c910 x0)) c910)))).trans ((s2_3 c910 c900 x0) : (op c910 (op (op (op c900 c910) c910) (op (op (op c900 x0) (op c910 x0)) c910))) = c900))
    have s2_10 : c900 = c901 := ((((s2_5 c910).symm : c900 = (op c910 (op (op (op c901 c910) c910) (op (op (op c900 c910) (op c910 c910)) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op (op (op c901 c910) c910) (op (op h (op c910 c910)) c910)))) s2_4) : (op c910 (op (op (op c901 c910) c910) (op (op (op c900 c910) (op c910 c910)) c910))) = (op c910 (op (op (op c901 c910) c910) (op (op (op c901 c910) (op c910 c910)) c910))))).trans ((s2_3 c910 c901 c910) : (op c910 (op (op (op c901 c910) c910) (op (op (op c901 c910) (op c910 c910)) c910))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x1 x2) (op x0 x2)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op (op (op x1 x2) (op x0 x2)) x0))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e22 : ∀ (x0 x1 x2 : M), (i1 x0 (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1)))) (e6 x1 x0 x2).symm) : (i1 x0 (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1))) = (i1 (op x1 (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1))) (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1)))).trans ((e8 x1 (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1))) : (i1 (op x1 (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1))) (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1))) = x1))
  have e55 : ∀ (x0 x2 x3 : M), (op (op (op x0 (i1 x0 x3)) (i1 x0 x3)) (op (op (op x0 x2) (op (i1 x0 x3) x2)) (i1 x0 x3))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (op (op x0 h) h) (op (op (op x0 x2) (op h x2)) h)), (e22 x0 h x2)⟩) (op (op (op x0 (i1 x0 x3)) (i1 x0 x3)) (op (op (op x0 x2) (op (i1 x0 x3) x2)) (i1 x0 x3))) x3 (e22 x0 (i1 x0 x3) x2)
  obtain ⟨d2, e56⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) x0) (op (op (op x1 x0) (op x0 x0)) x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (op (op (op x1 x0) (op x0 x0)) x0)), fun x0 x1 => rfl⟩
  have e58 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e56 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (op (op x0 x1) x1) (op (op (op x0 x1) (op x1 x1)) x1)))).trans ((e22 x0 x1 x1) : (i1 x0 (op (op (op x0 x1) x1) (op (op (op x0 x1) (op x1 x1)) x1))) = x1))
  have e59 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e56 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (op (op x0 (i1 x0 x1)) (i1 x0 x1)) (op (op (op x0 (i1 x0 x1)) (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1)))).trans ((e55 x0 (i1 x0 x1) x1) : (op (op (op x0 (i1 x0 x1)) (i1 x0 x1)) (op (op (op x0 (i1 x0 x1)) (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1))) = x1))
  have e73 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e58 x1 x0).symm) : (op x0 (d2 x0 x1)) = (op (i1 x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e7 x1 (d2 x0 x1)) : (op (i1 x1 (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e76 : ∀ (x0 x1 : M), (d2 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e8 x0 x1).symm) : (d2 x0 (op x0 x1)) = (d2 (i1 (op x0 x1) x1) (op x0 x1))).trans ((e59 (op x0 x1) x1) : (d2 (i1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e80 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op x2 (op x0 (d2 x1 x2))) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op (op h (op x0 (d2 x1 x2))) x0)))) (e73 x1 x2).symm) : (op x0 (op (op (op x1 x0) x0) (op (op x2 (op x0 (d2 x1 x2))) x0))) = (op x0 (op (op (op x1 x0) x0) (op (op (op x1 (d2 x1 x2)) (op x0 (d2 x1 x2))) x0)))).trans ((e6 x0 x1 (d2 x1 x2)) : (op x0 (op (op (op x1 x0) x0) (op (op (op x1 (d2 x1 x2)) (op x0 (d2 x1 x2))) x0))) = x1))
  have e147 : ∀ (x0 x1 : M), (op x0 (op (op (op x0 x0) x0) (op (op x1 x1) x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op (op x0 x0) x0) (op (op x1 h) x0)))) (e73 x0 x1).symm) : (op x0 (op (op (op x0 x0) x0) (op (op x1 x1) x0))) = (op x0 (op (op (op x0 x0) x0) (op (op x1 (op x0 (d2 x0 x1))) x0)))).trans ((e80 x0 x0 x1) : (op x0 (op (op (op x0 x0) x0) (op (op x1 (op x0 (d2 x0 x1))) x0))) = x0))
  have e152 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) (op (op x1 x1) x0)) = (d2 x0 x0) := fun x0 x1 => (((e76 x0 (op (op (op x0 x0) x0) (op (op x1 x1) x0))).symm : (op (op (op x0 x0) x0) (op (op x1 x1) x0)) = (d2 x0 (op x0 (op (op (op x0 x0) x0) (op (op x1 x1) x0))))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e147 x0 x1)) : (d2 x0 (op x0 (op (op (op x0 x0) x0) (op (op x1 x1) x0)))) = (d2 x0 x0)))
  have e160 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 (op (op x1 x1) x1) (d2 x1 x1)) := fun x0 x1 => (((e76 (op (op x1 x1) x1) (op (op x0 x0) x1)).symm : (op (op x0 x0) x1) = (d2 (op (op x1 x1) x1) (op (op (op x1 x1) x1) (op (op x0 x0) x1)))).trans ((congrArg (fun (h : M) => (d2 (op (op x1 x1) x1) h)) (e152 x1 x0)) : (d2 (op (op x1 x1) x1) (op (op (op x1 x1) x1) (op (op x0 x0) x1))) = (d2 (op (op x1 x1) x1) (d2 x1 x1))))
  have e177 : ∀ (x0 x1 : M), (op x0 x0) = (i1 (d2 (op (op x1 x1) x1) (d2 x1 x1)) x1) := fun x0 x1 => (((e8 (op x0 x0) x1).symm : (op x0 x0) = (i1 (op (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e160 x0 x1)) : (i1 (op (op x0 x0) x1) x1) = (i1 (d2 (op (op x1 x1) x1) (d2 x1 x1)) x1)))
  have e226 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e8 (op x0 x0) x0).symm : (op x0 x0) = (i1 (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e160 x0 x0)) : (i1 (op (op x0 x0) x0) x0) = (i1 (d2 (op (op x0 x0) x0) (d2 x0 x0)) x0))).trans ((e177 x1 x0).symm : (i1 (d2 (op (op x0 x0) x0) (d2 x0 x0)) x0) = (op x1 x1)))
  have e246 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 x1) := fun x0 x1 => (((e226 (op (op x1 x1) x1) x0).symm : (op x0 x0) = (op (op (op x1 x1) x1) (op (op x1 x1) x1))).trans ((e152 x1 x1) : (op (op (op x1 x1) x1) (op (op x1 x1) x1)) = (d2 x1 x1)))
  have e265 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e246 x1 x0)) : (op x0 (op x1 x1)) = (op x0 (d2 x0 x0))).trans ((e73 x0 x0) : (op x0 (d2 x0 x0)) = x0))
  have e303 : ∀ (x0 x1 : M), (d2 x0 x1) = x0 := fun x0 x1 => (((((e265 (d2 x0 x1) (op x1 (d2 x0 x1))).symm : (d2 x0 x1) = (op (d2 x0 x1) (op (op x1 (d2 x0 x1)) (op x1 (d2 x0 x1))))).trans ((congrArg (fun (h : M) => (op (d2 x0 x1) (op (op h (d2 x0 x1)) (op x1 (d2 x0 x1))))) (e73 x0 x1).symm) : (op (d2 x0 x1) (op (op x1 (d2 x0 x1)) (op x1 (d2 x0 x1)))) = (op (d2 x0 x1) (op (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (op x1 (d2 x0 x1)))))).trans ((congrArg (fun (h : M) => (op (d2 x0 x1) (op (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (op h (d2 x0 x1))))) (e265 x1 (d2 x0 x1)).symm) : (op (d2 x0 x1) (op (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (op x1 (d2 x0 x1)))) = (op (d2 x0 x1) (op (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (op (op x1 (op (d2 x0 x1) (d2 x0 x1))) (d2 x0 x1)))))).trans ((e80 (d2 x0 x1) x0 x1) : (op (d2 x0 x1) (op (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (op (op x1 (op (d2 x0 x1) (d2 x0 x1))) (d2 x0 x1)))) = x0))
  have e307 : ∀ (x0 x1 : M), (i1 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e303 x1 x0).symm) : (i1 x0 x1) = (i1 x0 (d2 x1 x0))).trans ((e58 x0 x1) : (i1 x0 (d2 x1 x0)) = x1))
  have e308 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e307 x1 x0).symm) : (op x0 x0) = (op (i1 x1 x0) x0)).trans ((e7 x1 x0) : (op (i1 x1 x0) x0) = x1))
  intro ua ub
  exact (e308 ua ua).symm.trans (e308 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x0 x2) (op x1 x2)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

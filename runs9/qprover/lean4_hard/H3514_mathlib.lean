import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) (op x2 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) (op x2 x0))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x1))) x0) x0) = x1)
    have s2_4 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s2_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x1 x1)) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 (op x1 x1)) h)) x0) x0)) (s2_3 x1 x2 x0).symm) : (op (op (op x0 (op (op x1 (op x1 x1)) x2)) x0) x0) = (op (op (op x0 (op (op x1 (op x1 x1)) (op (op (op x1 (op (op x2 (op x2 x2)) (op x0 x2))) x1) x1))) x0) x0)).trans ((s2_3 x0 x1 (op (op x1 (op (op x2 (op x2 x2)) (op x0 x2))) x1)) : (op (op (op x0 (op (op x1 (op x1 x1)) (op (op (op x1 (op (op x2 (op x2 x2)) (op x0 x2))) x1) x1))) x0) x0) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 (op c900 c900)) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h c900)) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 (op c900 c900)) c900)) c900) c900) = (op (op (op c900 (op (op c901 (op c901 c901)) c900)) c900) c900))).trans ((s2_7 c900 c901 c900) : (op (op (op c900 (op (op c901 (op c901 c901)) c900)) c900) c900) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1)⟩
  have j10 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s10_11 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x1))) x0) x0) = x1)
    have s10_12 : ∀ (x0 : M), (op (i1 x0) (op (i1 x0) (i1 x0))) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (op (i1 x0) (i1 x0))) = x0)
    have s10_20 : (op c900 (op c910 c911)) = (op c901 (op c910 c911)) := (hyp : (op c900 (op c910 c911)) = (op c901 (op c910 c911)))
    have s10_39 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x2 (i1 x1)))) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h (op x2 (i1 x1)))) x0) x0)) (s10_12 x1).symm) : (op (op (op x0 (op x1 (op x2 (i1 x1)))) x0) x0) = (op (op (op x0 (op (op (i1 x1) (op (i1 x1) (i1 x1))) (op x2 (i1 x1)))) x0) x0)).trans ((s10_11 x0 (i1 x1) x2) : (op (op (op x0 (op (op (i1 x1) (op (i1 x1) (i1 x1))) (op x2 (i1 x1)))) x0) x0) = (i1 x1)))
    have s10_47 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) x0) x0)) (s10_11 (i1 x1) x2 x0).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op x1 (op (op (op (i1 x1) (op (op x2 (op x2 x2)) (op x0 x2))) (i1 x1)) (i1 x1)))) x0) x0)).trans ((s10_39 x0 x1 (op (op (i1 x1) (op (op x2 (op x2 x2)) (op x0 x2))) (i1 x1))) : (op (op (op x0 (op x1 (op (op (op (i1 x1) (op (op x2 (op x2 x2)) (op x0 x2))) (i1 x1)) (i1 x1)))) x0) x0) = (i1 x1)))
    have s10_62 : (i1 c900) = (i1 c901) := ((((s10_47 c900 c900 (op c910 c911)).symm : (i1 c900) = (op (op (op c900 (op c900 (op c910 c911))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s10_20) : (op (op (op c900 (op c900 (op c910 c911))) c900) c900) = (op (op (op c900 (op c901 (op c910 c911))) c900) c900))).trans ((s10_47 c900 c901 (op c910 c911)) : (op (op (op c900 (op c901 (op c910 c911))) c900) c900) = (i1 c901)))
    have s10_65 : c900 = c901 := ((((((s10_12 c900).symm : c900 = (op (i1 c900) (op (i1 c900) (i1 c900)))).trans ((congrArg (fun (h : M) => (op h (op (i1 c900) (i1 c900)))) s10_62) : (op (i1 c900) (op (i1 c900) (i1 c900))) = (op (i1 c901) (op (i1 c900) (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 c901) (op h (i1 c900)))) s10_62) : (op (i1 c901) (op (i1 c900) (i1 c900))) = (op (i1 c901) (op (i1 c901) (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 c901) (op (i1 c901) h))) s10_62) : (op (i1 c901) (op (i1 c901) (i1 c900))) = (op (i1 c901) (op (i1 c901) (i1 c901))))).trans ((s10_12 c901) : (op (i1 c901) (op (i1 c901) (i1 c901))) = c901))
    exact (s10_65 : c900 = c901)
  obtain ⟨i5, e10⟩ : ∃ i5 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i5 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j10 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j10 x1 x2 a b h) x3)⟩
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x1))) x0) x0) = x1)
  have e21 : ∀ (x0 x1 x2 : M), (op (i5 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e10 x1 x2 x0) : (op (i5 x0 x1 x2) (op x1 x2)) = x0)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e25 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e24 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e45 : ∀ (x0 x1 : M), (op (i5 x0 x1 (op x1 x1)) (d1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (i5 x0 x1 (op x1 x1)) h)) (e25 x1).symm) : (op (i5 x0 x1 (op x1 x1)) (d1 x1)) = (op (i5 x0 x1 (op x1 x1)) (op x1 (op x1 x1)))).trans ((e21 x0 x1 (op x1 x1)) : (op (i5 x0 x1 (op x1 x1)) (op x1 (op x1 x1))) = x0))
  obtain ⟨d2, e68⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i5 x0 x1 (op x1 x1)) := ⟨fun x0 x1 => (i5 x0 x1 (op x1 x1)), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (op (d2 x0 x1) (d1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e68 x0 x1)) : (op (d2 x0 x1) (d1 x1)) = (op (i5 x0 x1 (op x1 x1)) (d1 x1))).trans ((e45 x0 x1) : (op (i5 x0 x1 (op x1 x1)) (d1 x1)) = x0))
  have e81 : ∀ (x0 x1 x2 : M), (op (i5 x0 (d2 x1 x2) (d1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i5 x0 (d2 x1 x2) (d1 x2)) h)) (e70 x1 x2).symm) : (op (i5 x0 (d2 x1 x2) (d1 x2)) x1) = (op (i5 x0 (d2 x1 x2) (d1 x2)) (op (d2 x1 x2) (d1 x2)))).trans ((e21 x0 (d2 x1 x2) (d1 x2)) : (op (i5 x0 (d2 x1 x2) (d1 x2)) (op (d2 x1 x2) (d1 x2))) = x0))
  obtain ⟨d3, e105⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i5 x0 (d2 x1 x0) (d1 x0)) := ⟨fun x0 x1 => (i5 x0 (d2 x1 x0) (d1 x0)), fun x0 x1 => rfl⟩
  have e107 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e105 x0 x1)) : (op (d3 x0 x1) x1) = (op (i5 x0 (d2 x1 x0) (d1 x0)) x1)).trans ((e81 x0 x1 x0) : (op (i5 x0 (d2 x1 x0) (d1 x0)) x1) = x0))
  have e242 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (d1 x1) (op x2 x1))) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h (op x2 x1))) x0) x0)) (e25 x1).symm) : (op (op (op x0 (op (d1 x1) (op x2 x1))) x0) x0) = (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x1))) x0) x0)).trans ((e12 x0 x1 x2) : (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x1))) x0) x0) = x1))
  have e251 : ∀ (x0 x2 x3 : M), (op (d1 (op (op (op x0 x3) x0) x0)) (op x2 (op (op (op x0 x3) x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (d1 h) (op x2 h)), (e242 x0 h x2)⟩) (op (d1 (op (op (op x0 x3) x0) x0)) (op x2 (op (op (op x0 x3) x0) x0))) x3 (e242 x0 (op (op (op x0 x3) x0) x0) x2)
  obtain ⟨d5, e252⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (d1 x0) (op x0 x0)) := ⟨fun x0 => (op (d1 x0) (op x0 x0)), fun x0 => rfl⟩
  have e255 : ∀ (x0 x1 : M), (d5 (op (op (op x0 x1) x0) x0)) = x1 := fun x0 x1 => (((e252 (op (op (op x0 x1) x0) x0)) : (d5 (op (op (op x0 x1) x0) x0)) = (op (d1 (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)))).trans ((e251 x0 (op (op (op x0 x1) x0) x0) x1) : (op (d1 (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e347 : ∀ (x0 x1 : M), (op (d1 x0) (op x1 x0)) = (d5 x0) := fun x0 x1 => (((e255 x0 (op (d1 x0) (op x1 x0))).symm : (op (d1 x0) (op x1 x0)) = (d5 (op (op (op x0 (op (d1 x0) (op x1 x0))) x0) x0))).trans ((congrArg (fun (h : M) => (d5 h)) (e242 x0 x0 x1)) : (d5 (op (op (op x0 (op (d1 x0) (op x1 x0))) x0) x0)) = (d5 x0)))
  have e565 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0) h)) (e107 x1 x0).symm) : (op (d1 x0) x1) = (op (d1 x0) (op (d3 x1 x0) x0))).trans ((e347 x0 (d3 x1 x0)) : (op (d1 x0) (op (d3 x1 x0) x0)) = (d5 x0)))
  have e612 : ∀ (x0 x1 : M), (d5 (op (op (d5 x0) (d1 x0)) (d1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op (op h (d1 x0)) (d1 x0)))) (e565 x0 x1).symm) : (d5 (op (op (d5 x0) (d1 x0)) (d1 x0))) = (d5 (op (op (op (d1 x0) x1) (d1 x0)) (d1 x0)))).trans ((e255 (d1 x0) x1) : (d5 (op (op (op (d1 x0) x1) (d1 x0)) (d1 x0))) = x1))
  intro ua ub
  exact (e612 ua ua).symm.trans (e612 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) (op x2 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

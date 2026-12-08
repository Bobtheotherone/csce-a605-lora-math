import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 x3))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 x3))) x0) x0) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 c900) (op c900 c900))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h (op c900 c900))) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 c900) (op c900 c900))) c900) c900) = (op (op (op c900 (op (op c901 c901) (op c900 c900))) c900) c900))).trans ((s2_3 c900 c901 c900 c900) : (op (op (op c900 (op (op c901 c901) (op c900 c900))) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 x3))) x0) x0) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_12 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s6_16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (s6_8 x2).symm) : (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (i1 x2) (i1 x2)))) x0) x0)).trans ((s6_7 x0 x1 (i1 x2) (i1 x2)) : (op (op (op x0 (op (op x1 x1) (op (i1 x2) (i1 x2)))) x0) x0) = x1))
    have s6_19 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0)).trans ((s6_16 x0 (i1 x1) x2) : (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0) = (i1 x1)))
    have s6_23 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0)).trans ((s6_19 x0 (i1 x1) (i1 x1)) : (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0) = (i1 (i1 x1))))
    have s6_32 : (i1 (i1 c900)) = (i1 (i1 c901)) := ((((s6_23 c910 c900).symm : (i1 (i1 c900)) = (op (op (op c910 c900) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s6_12) : (op (op (op c910 c900) c910) c910) = (op (op (op c910 c901) c910) c910))).trans ((s6_23 c910 c901) : (op (op (op c910 c901) c910) c910) = (i1 (i1 c901))))
    have s6_34 : (i1 c900) = (i1 c901) := (((((s6_8 (i1 c900)).symm : (i1 c900) = (op (i1 (i1 c900)) (i1 (i1 c900)))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 c900)))) s6_32) : (op (i1 (i1 c900)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c901)) h)) s6_32) : (op (i1 (i1 c901)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c901))))).trans ((s6_8 (i1 c901)) : (op (i1 (i1 c901)) (i1 (i1 c901))) = (i1 c901)))
    have s6_36 : c900 = c901 := (((((s6_8 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s6_34) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s6_34) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s6_8 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s6_36 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 x3))) x0) x0) = x1)
  have e16 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e19 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  have e50 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0)) (op x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op h h) (op x2 x3)), (e14 x0 h x2 x3)⟩) (op (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0)) (op x2 x3)) x4 (e14 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d3, e51⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) (op x0 x0)) := ⟨fun x0 => (op (op x0 x0) (op x0 x0)), fun x0 => rfl⟩
  have e52 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (d3 x0) := fun x0 => ((e51 x0).symm : (op (op x0 x0) (op x0 x0)) = (d3 x0))
  have e54 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0)) = x1 := fun x0 x1 => (((e51 (op (op (op x0 x1) x0) x0)) : (d3 (op (op (op x0 x1) x0) x0)) = (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)))).trans ((e50 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e110 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 x2)) = (d3 x0) := fun x0 x1 x2 => (((e54 x0 (op (op x0 x0) (op x1 x2))).symm : (op (op x0 x0) (op x1 x2)) = (d3 (op (op (op x0 (op (op x0 x0) (op x1 x2))) x0) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e14 x0 x0 x1 x2)) : (d3 (op (op (op x0 (op (op x0 x0) (op x1 x2))) x0) x0)) = (d3 x0)))
  have e119 : ∀ (x0 : M), (op x0 x0) = (i1 (d3 x0)) := fun x0 => (((e16 (op x0 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e52 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (i1 (d3 x0))))
  have e186 : ∀ (x0 : M), (i1 (i1 (d3 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e119 x0).symm) : (i1 (i1 (d3 x0))) = (i1 (op x0 x0))).trans ((e16 x0) : (i1 (op x0 x0)) = x0))
  have e187 : ∀ (x1 : M), (i1 (d3 (i1 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(i1 (d3 h)), (e186 h)⟩) (i1 (d3 (i1 x1))) x1 (e186 (i1 x1))
  have e188 : ∀ (x0 : M), (i1 (d3 (i1 x0))) = x0 := fun x0 => ((e187 x0) : (i1 (d3 (i1 x0))) = x0)
  have e196 : ∀ (x0 : M), (i1 (d3 x0)) = (d3 (i1 x0)) := fun x0 => (((congrArg (fun (h : M) => (i1 (d3 h))) (e188 x0).symm) : (i1 (d3 x0)) = (i1 (d3 (i1 (d3 (i1 x0)))))).trans ((e188 (d3 (i1 x0))) : (i1 (d3 (i1 (d3 (i1 x0))))) = (d3 (i1 x0))))
  have e271 : ∀ (x0 x1 x2 : M), (op (d3 (i1 x0)) (op x1 x2)) = (d3 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h (op x1 x2))) (e196 x0).symm) : (op (d3 (i1 x0)) (op x1 x2)) = (op (i1 (d3 x0)) (op x1 x2))).trans ((congrArg (fun (h : M) => (op h (op x1 x2))) (e119 x0).symm) : (op (i1 (d3 x0)) (op x1 x2)) = (op (op x0 x0) (op x1 x2)))).trans ((e110 x0 x1 x2) : (op (op x0 x0) (op x1 x2)) = (d3 x0)))
  have e272 : ∀ (x0 x1 : M), (op (d3 (i1 x0)) x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 (i1 x0)) h)) (e19 x0 x1).symm) : (op (d3 (i1 x0)) x1) = (op (d3 (i1 x0)) (op x0 (i3 x1 x0)))).trans ((e271 x0 x0 (i3 x1 x0)) : (op (d3 (i1 x0)) (op x0 (i3 x1 x0))) = (d3 x0)))
  have e284 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((e272 x0 (i3 x1 (d3 (i1 x0)))).symm : (d3 x0) = (op (d3 (i1 x0)) (i3 x1 (d3 (i1 x0))))).trans ((e19 (d3 (i1 x0)) x1) : (op (d3 (i1 x0)) (i3 x1 (d3 (i1 x0)))) = x1))
  intro ua ub
  exact (e284 ua ua).symm.trans (e284 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

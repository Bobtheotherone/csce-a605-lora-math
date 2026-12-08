import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c910) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) c910) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) c910) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c900) c910) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 c900) c910) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) x0) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_20 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 x2)) x1) x1)) (s6_8 x1 x0).symm) : (op (op (op (op x0 x1) (op x1 x2)) x1) x1) = (op (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) x1) x1)).trans ((s6_7 x1 (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) x1) x1) = x2))
    have s6_37 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) x1)) (s6_20 x0 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) x1) = (op (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) x1) (op x1 x2)) x1) x1)).trans ((s6_20 (op (op (op x0 x1) (op x1 x0)) x1) x1 x2) : (op (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) x1) (op x1 x2)) x1) x1) = x2))
    have s6_45 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s6_37 x0 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1)).trans ((s6_37 (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1 x2) : (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1) = x2))
    exact (((s6_45 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s6_45 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) x0) = x2)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e13 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) x0) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) x0) = x1)
  have e19 : ∀ (x0 x2 : M), (op x0 (i3 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (i3 h x0)), (e13 x0 h)⟩) (op x0 (i3 (op x2 x0) x0)) x2 (e13 x0 (op x2 x0))
  have e20 : ∀ (x0 x1 : M), (op x0 (i3 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e19 x0 x1) : (op x0 (i3 (op x1 x0) x0)) = x1)
  have e27 : ∀ (x0 x1 : M), (i3 (op x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e10 x1 (i3 (op x0 x1) x1)).symm : (i3 (op x0 x1) x1) = (i1 (op x1 (i3 (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e20 x1 x0)) : (i1 (op x1 (i3 (op x0 x1) x1)) x1) = (i1 x0 x1)))
  have e38 : ∀ (x0 x1 : M), (i1 x0 (i1 x1 x0)) = (i3 x1 (i1 x1 x0)) := fun x0 x1 => (((e27 x0 (i1 x1 x0)).symm : (i1 x0 (i1 x1 x0)) = (i3 (op x0 (i1 x1 x0)) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (i3 h (i1 x1 x0))) (e9 x0 x1)) : (i3 (op x0 (i1 x1 x0)) (i1 x1 x0)) = (i3 x1 (i1 x1 x0))))
  have e46 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) x0) (op x0 (op x3 x0))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) (op x0 h)) x0), (e8 x0 x1 h)⟩) (op (op (op (op x0 x1) x0) (op x0 (op x3 x0))) x0) x3 (e8 x0 x1 (op x3 x0))
  obtain ⟨d1, e47⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) x1) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e47 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) x1) (op x1 x0)) x1) x1)).trans ((e8 x1 x0 x0) : (op (op (op (op (op x1 x0) x1) (op x1 x0)) x1) x1) = x0))
  have e50 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e47 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) x1) (op x1 (op x0 x1))) x1)).trans ((e46 x1 (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) x1) (op x1 (op x0 x1))) x1) = x0))
  have e52 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (op x0 (op (op x3 x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op x0 h)), (e8 x0 x1 h)⟩) (op (op (op x0 x1) x0) (op x0 (op (op x3 x0) x0))) x3 (e8 x0 x1 (op (op x3 x0) x0))
  obtain ⟨d2, e53⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e53 x1 x0).symm : (op (op (op x0 x1) x0) (op x0 x1)) = (d2 x1 x0))
  have e56 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e53 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op x0 x1) x1)) x1) (op x1 (op (op x0 x1) x1)))).trans ((e52 x1 (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op x0 x1) x1)) x1) (op x1 (op (op x0 x1) x1))) = x0))
  have e58 : ∀ (x0 x1 x3 : M), (op x0 (op (op (op (op (op x0 x1) x0) x3) x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op (op x0 x1) x0) h) x0) x0)) (fun (h : M) => ⟨(op x0 h), (e8 x0 x1 h)⟩) (op x0 (op (op (op (op (op x0 x1) x0) x3) x0) x0)) x3 (e8 x0 x1 (op (op (op (op (op x0 x1) x0) x3) x0) x0))
  have e59 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op (op x0 x1) x0) x2) x0) x0)) = x2 := fun x0 x1 x2 => ((e58 x0 x1 x2) : (op x0 (op (op (op (op (op x0 x1) x0) x2) x0) x0)) = x2)
  have e104 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e49 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e56 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e123 : ∀ (x0 x1 : M), (i3 (d2 x0 x1) (op x1 x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i3 h (op x1 x0))) (e54 x1 x0).symm) : (i3 (d2 x0 x1) (op x1 x0)) = (i3 (op (op (op x1 x0) x1) (op x1 x0)) (op x1 x0))).trans ((e27 (op (op x1 x0) x1) (op x1 x0)) : (i3 (op (op (op x1 x0) x1) (op x1 x0)) (op x1 x0)) = (i1 (op (op x1 x0) x1) (op x1 x0)))).trans ((e10 (op x1 x0) x1) : (i1 (op (op x1 x0) x1) (op x1 x0)) = x1))
  have e274 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x0) x2) = x0 := fun x0 x1 x2 => ((((((e27 (op (op x0 x1) x0) x2).symm : (i1 (op (op x0 x1) x0) x2) = (i3 (op (op (op x0 x1) x0) x2) x2)).trans ((congrArg (fun (h : M) => (i3 h x2)) (e50 (op (op (op x0 x1) x0) x2) x0).symm) : (i3 (op (op (op x0 x1) x0) x2) x2) = (i3 (d1 (op (op (op (op x0 x1) x0) x2) x0) x0) x2))).trans ((congrArg (fun (h : M) => (i3 h x2)) (e104 (op (op (op (op x0 x1) x0) x2) x0) x0).symm) : (i3 (d1 (op (op (op (op x0 x1) x0) x2) x0) x0) x2) = (i3 (d2 (op (op (op (op (op x0 x1) x0) x2) x0) x0) x0) x2))).trans ((congrArg (fun (h : M) => (i3 (d2 (op (op (op (op (op x0 x1) x0) x2) x0) x0) x0) h)) (e59 x0 x1 x2).symm) : (i3 (d2 (op (op (op (op (op x0 x1) x0) x2) x0) x0) x0) x2) = (i3 (d2 (op (op (op (op (op x0 x1) x0) x2) x0) x0) x0) (op x0 (op (op (op (op (op x0 x1) x0) x2) x0) x0))))).trans ((e123 (op (op (op (op (op x0 x1) x0) x2) x0) x0) x0) : (i3 (d2 (op (op (op (op (op x0 x1) x0) x2) x0) x0) x0) (op x0 (op (op (op (op (op x0 x1) x0) x2) x0) x0))) = x0))
  have e295 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = x2 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (i1 x0 h)) (e274 x1 x2 x0).symm) : (i1 x0 x1) = (i1 x0 (i1 (op (op x1 x2) x1) x0))).trans ((e38 x0 (op (op x1 x2) x1)) : (i1 x0 (i1 (op (op x1 x2) x1) x0)) = (i3 (op (op x1 x2) x1) (i1 (op (op x1 x2) x1) x0)))).trans ((congrArg (fun (h : M) => (i3 (op (op x1 x2) x1) h)) (e274 x1 x2 x0)) : (i3 (op (op x1 x2) x1) (i1 (op (op x1 x2) x1) x0)) = (i3 (op (op x1 x2) x1) x1))).trans ((e27 (op x1 x2) x1) : (i3 (op (op x1 x2) x1) x1) = (i1 (op x1 x2) x1))).trans ((e10 x1 x2) : (i1 (op x1 x2) x1) = x2))
  intro ua ub
  exact (e295 ua ua ua).symm.trans (e295 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

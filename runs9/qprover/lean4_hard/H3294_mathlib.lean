import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op (op c910 c900) c900) c910) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op h c900) c910) (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op (op c910 c900) c900) c910) (op c910 c900)) c910) c910) = (op (op (op (op (op (op c910 c901) c900) c910) (op c910 c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c910 c901) c900) c910) h) c910) c910)) s2_4) : (op (op (op (op (op (op c910 c901) c900) c910) (op c910 c900)) c910) c910) = (op (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) c911) = (op (op c901 c910) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 x2)) x1) x1)) (s4_6 (op x1 x2) x0).symm) : (op (op (op (op x0 x1) (op x1 x2)) x1) x1) = (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 x2)) x1) x1)).trans ((s4_5 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 x2)) x1) x1) = x2))
    have s4_19 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) x1)) (s4_10 x0 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) x1) = (op (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) x1) (op x1 x2)) x1) x1)).trans ((s4_10 (op (op (op x0 x1) (op x1 x0)) x1) x1 x2) : (op (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) x1) (op x1 x2)) x1) x1) = x2))
    have s4_24 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_19 x0 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1)).trans ((s4_19 (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1 x2) : (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1) = x2))
    exact (((s4_24 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s4_24 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (op (i2 x0 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) x2) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i1 x0 (op (i2 x0 x1 x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (i2 x0 x1 x2) x1))) (e9 x0 x1 x2).symm) : (i1 x0 (op (i2 x0 x1 x2) x1)) = (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1))).trans ((e8 (op (i2 x0 x1 x2) x1) x2) : (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1)) = x2))
  have e41 : ∀ (x0 x1 x3 : M), (op (i2 x0 x1 (i1 x0 x3)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (i2 x0 x1 h) x1), (e20 x0 x1 h)⟩) (op (i2 x0 x1 (i1 x0 x3)) x1) x3 (e20 x0 x1 (i1 x0 x3))
  obtain ⟨d2, e42⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e42 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (i2 x0 x1 x1) x1))).trans ((e20 x0 x1 x1) : (i1 x0 (op (i2 x0 x1 x1) x1)) = x1))
  have e45 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e42 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e41 x0 (i1 x0 x1) x1) : (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e44 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i1 x1 (d2 x0 x1)))).trans ((e7 (d2 x0 x1) x1) : (op (d2 x0 x1) (i1 x1 (d2 x0 x1))) = x1))
  have e51 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e8 x1 x0).symm) : (d2 x0 (op x1 x0)) = (d2 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e45 (op x1 x0) x1) : (d2 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e134 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op (op x3 x0) x0)) x2) x0) (op x0 (op (op x3 x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) x2) x0) (op x0 h)), (e6 x0 h x2)⟩) (op (op (op (op x0 (op (op x3 x0) x0)) x2) x0) (op x0 (op (op x3 x0) x0))) x3 (e6 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e135⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op (op x1 x0) x0) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e136 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x1) x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e135 x1 x0).symm : (op (op (op (op x0 x1) x1) x0) (op x0 x1)) = (d3 x1 x0))
  have e138 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e135 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) x1) (op x1 (op (op x0 x1) x1)))).trans ((e134 x1 (op (op x0 x1) x1) x0) : (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) x1) (op x1 (op (op x0 x1) x1))) = x0))
  have e140 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 x2)) x1) x1)) (e7 (op x1 x2) x0).symm) : (op (op (op (op x0 x1) (op x1 x2)) x1) x1) = (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 x2)) x1) x1)).trans ((e6 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 x2)) x1) x1) = x2))
  have e157 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e48 x1 x0).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x1 x0) x1) x1) x1)).trans ((e138 (d2 x1 x0) x1) : (d3 (op (op (d2 x1 x0) x1) x1) x1) = (d2 x1 x0)))
  have e227 : ∀ (x0 x1 x3 : M), (op x1 (op (op (op (op x0 x1) x3) x1) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) h) x1) x1)) (fun (h : M) => ⟨(op x1 h), (e140 x0 x1 h)⟩) (op x1 (op (op (op (op x0 x1) x3) x1) x1)) x3 (e140 x0 x1 (op (op (op (op x0 x1) x3) x1) x1))
  have e228 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x1 x0) x2) x0) x0)) = x2 := fun x0 x1 x2 => ((e227 x1 x0 x2) : (op x0 (op (op (op (op x1 x0) x2) x0) x0)) = x2)
  have e296 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) x0))) (e140 x0 x0 x1).symm) : (op x0 (op (op x1 x0) x0)) = (op x0 (op (op (op (op (op (op x0 x0) (op x0 x1)) x0) x0) x0) x0))).trans ((e228 x0 (op (op x0 x0) (op x0 x1)) x0) : (op x0 (op (op (op (op (op (op x0 x0) (op x0 x1)) x0) x0) x0) x0)) = x0))
  have e316 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = x1 := fun x0 x1 => (((((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e296 x0 x1).symm) : (op (op x0 x0) x0) = (op (op x0 x0) (op x0 (op (op x1 x0) x0)))).trans ((congrArg (fun (h : M) => (op (op h x0) (op x0 (op (op x1 x0) x0)))) (e296 x0 x1).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) x0))) = (op (op (op x0 (op (op x1 x0) x0)) x0) (op x0 (op (op x1 x0) x0))))).trans ((congrArg (fun (h : M) => (op (op (op h (op (op x1 x0) x0)) x0) (op x0 (op (op x1 x0) x0)))) (e296 x0 x1).symm) : (op (op (op x0 (op (op x1 x0) x0)) x0) (op x0 (op (op x1 x0) x0))) = (op (op (op (op x0 (op (op x1 x0) x0)) (op (op x1 x0) x0)) x0) (op x0 (op (op x1 x0) x0))))).trans ((e136 x0 (op (op x1 x0) x0)) : (op (op (op (op x0 (op (op x1 x0) x0)) (op (op x1 x0) x0)) x0) (op x0 (op (op x1 x0) x0))) = (d3 (op (op x1 x0) x0) x0))).trans ((e157 (op x1 x0) x0) : (d3 (op (op x1 x0) x0) x0) = (d2 x0 (op x1 x0)))).trans ((e51 x0 x1) : (d2 x0 (op x1 x0)) = x1))
  intro ua ub
  exact (e316 ua ua).symm.trans (e316 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

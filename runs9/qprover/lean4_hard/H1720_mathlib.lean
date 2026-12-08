import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op x0 (op (op x0 x2) x2))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op x0 (op (op x0 x2) x2))) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op c900 c910) c910)) = (op c901 (op (op c901 c910) c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 (op (op x1 x2) x2))) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op x1 (op (op x1 x2) x2))) x2) = x1)
    have s2_4 : (op c900 (op (op c900 c910) c910)) = (op c901 (op (op c901 c910) c910)) := (hyp : (op c900 (op (op c900 c910) c910)) = (op c901 (op (op c901 c910) c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op (op c900 c900) (op c900 (op (op c900 c910) c910))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) h) c910)) s2_4) : (op (op (op c900 c900) (op c900 (op (op c900 c910) c910))) c910) = (op (op (op c900 c900) (op c901 (op (op c901 c910) c910))) c910))).trans ((s2_3 c900 c901 c910) : (op (op (op c900 c900) (op c901 (op (op c901 c910) c910))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op (i1 x2 x1) x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x0 x1) x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x0 x1) x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x0 x1) x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op (op x0 x1) x1)) x1) x0 (e2 x1 (op x0 (op (op x0 x1) x1)))
  have j4 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 (op (op x1 x2) x2))) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op x1 (op (op x1 x2) x2))) x2) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (op (i1 x0 x1) x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (op (i1 x0 x1) x1) x1)) = x0)
    have s4_8 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (s4_6 x1 x2).symm) : (op (op (op x0 x0) x1) x2) = (op (op (op x0 x0) (op (i1 x1 x2) (op (op (i1 x1 x2) x2) x2))) x2)).trans ((s4_5 x0 (i1 x1 x2) x2) : (op (op (op x0 x0) (op (i1 x1 x2) (op (op (i1 x1 x2) x2) x2))) x2) = (i1 x1 x2)))
    have s4_20 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_15 c900 c900 x0).symm : (i1 c900 x0) = (op (op (op c900 c900) c900) x0)).trans ((congrArg (fun (h : M) => (op h x0)) s4_8) : (op (op (op c900 c900) c900) x0) = (op (op (op c901 c901) c901) x0))).trans ((s4_15 c901 c901 x0) : (op (op (op c901 c901) c901) x0) = (i1 c901 x0)))
    have s4_23 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (i1 c900 c900) (op (op (i1 c900 c900) c900) c900))).trans ((congrArg (fun (h : M) => (op h (op (op (i1 c900 c900) c900) c900))) (s4_20 c900)) : (op (i1 c900 c900) (op (op (i1 c900 c900) c900) c900)) = (op (i1 c901 c900) (op (op (i1 c900 c900) c900) c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901 c900) (op (op h c900) c900))) (s4_20 c900)) : (op (i1 c901 c900) (op (op (i1 c900 c900) c900) c900)) = (op (i1 c901 c900) (op (op (i1 c901 c900) c900) c900)))).trans ((s4_6 c901 c900) : (op (i1 c901 c900) (op (op (i1 c901 c900) c900) c900)) = c901))
    exact (s4_23 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => j4 (i2 (op (op x0 x0) x0)) x0 (e4 (op (op x0 x0) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 (op (op x1 x2) x2))) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op x1 (op (op x1 x2) x2))) x2) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x0 x1) x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op (op x0 x1) x1)) x1) = x0)
  have e12 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => ((e5 x0) : (i2 (op (op x0 x0) x0)) = x0)
  have e15 : ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op (op h h) h), (e12 h)⟩) (op (op (i2 x1) (i2 x1)) (i2 x1)) x1 (e12 (i2 x1))
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e16 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e16 x0)) : (i2 (d1 x0)) = (i2 (op (op x0 x0) x0))).trans ((e12 x0) : (i2 (op (op x0 x0) x0)) = x0))
  have e19 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e16 (i2 x0)) : (d1 (i2 x0)) = (op (op (i2 x0) (i2 x0)) (i2 x0))).trans ((e15 x0) : (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0))
  have e26 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op (i1 x2 x1) x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op (op h x1) x1)), (e10 h x1)⟩) (op (i1 x2 x1) (op (op (i1 x2 x1) x1) x1)) x2 (e10 (i1 x2 x1) x1)
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x1)) = (d2 x0 x1) := fun x0 x1 => ((e27 x0 x1).symm : (op x0 (op (op x0 x1) x1)) = (d2 x0 x1))
  have e30 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e27 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (op (i1 x0 x1) x1) x1))).trans ((e26 x1 x0) : (op (i1 x0 x1) (op (op (i1 x0 x1) x1) x1)) = x0))
  have e51 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (d2 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (e28 x1 x2).symm) : (op (op (op x0 x0) (d2 x1 x2)) x2) = (op (op (op x0 x0) (op x1 (op (op x1 x2) x2))) x2)).trans ((e8 x0 x1 x2) : (op (op (op x0 x0) (op x1 (op (op x1 x2) x2))) x2) = x1))
  have e52 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (d2 (op x3 x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 x0) (d2 h x2)), (e51 x0 h x2)⟩) (op (op x0 x0) (d2 (op x3 x2) x2)) x3 (e51 x0 (op x3 x2) x2)
  obtain ⟨d3, e53⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x0) (d2 x0 x1)) := ⟨fun x0 x1 => (op (op x0 x0) (d2 x0 x1)), fun x0 x1 => rfl⟩
  have e56 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e53 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (op (op x0 x1) (op x0 x1)) (d2 (op x0 x1) x1))).trans ((e52 (op x0 x1) x1 x0) : (op (op (op x0 x1) (op x0 x1)) (d2 (op x0 x1) x1)) = x0))
  have e57 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d2 (op x1 x2) x2)) = x1 := fun x0 x1 x2 => ((e52 x0 x2 x1) : (op (op x0 x0) (d2 (op x1 x2) x2)) = x1)
  have e58 : ∀ (x0 x2 x3 : M), (d2 (op (op (op x0 x0) x3) x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x2)) (fun (h : M) => ⟨(d2 h x2), (e51 x0 h x2)⟩) (d2 (op (op (op x0 x0) x3) x2) x2) x3 (e51 x0 (op (op (op x0 x0) x3) x2) x2)
  have e59 : ∀ (x0 x1 x2 : M), (d2 (op (op (op x0 x0) x1) x2) x2) = x1 := fun x0 x1 x2 => ((e58 x0 x2 x1) : (d2 (op (op (op x0 x0) x1) x2) x2) = x1)
  have e60 : ∀ (x0 x1 : M), (op (d1 (d2 x0 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 (d2 x0 x1)).symm) : (op (d1 (d2 x0 x1)) x1) = (op (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) x1)).trans ((e51 (d2 x0 x1) x0 x1) : (op (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) x1) = x0))
  have e67 : ∀ (x0 : M), (d3 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e17 x0).symm) : (d3 (d1 x0) x0) = (d3 (op (op x0 x0) x0) x0)).trans ((e56 (op x0 x0) x0) : (d3 (op (op x0 x0) x0) x0) = (op x0 x0)))
  have e69 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) (op (op x0 x1) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op (op x0 x1) x1))) (e28 x0 x1).symm) : (d3 (d2 x0 x1) (op (op x0 x1) x1)) = (d3 (op x0 (op (op x0 x1) x1)) (op (op x0 x1) x1))).trans ((e56 x0 (op (op x0 x1) x1)) : (d3 (op x0 (op (op x0 x1) x1)) (op (op x0 x1) x1)) = x0))
  have e80 : ∀ (x0 x1 : M), (d1 (d2 (op x0 x1) x1)) = x0 := fun x0 x1 => (((e17 (d2 (op x0 x1) x1)).symm : (d1 (d2 (op x0 x1) x1)) = (op (op (d2 (op x0 x1) x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e57 (d2 (op x0 x1) x1) x0 x1) : (op (op (d2 (op x0 x1) x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = x0))
  have e115 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h) x1)) (e30 x0 x1).symm) : (op (d1 x0) x1) = (op (d1 (d2 (i1 x0 x1) x1)) x1)).trans ((e60 (i1 x0 x1) x1) : (op (d1 (d2 (i1 x0 x1) x1)) x1) = (i1 x0 x1)))
  have e123 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (i2 x0) := fun x0 x1 => (((e18 (d2 (op x0 x1) x1)).symm : (d2 (op x0 x1) x1) = (i2 (d1 (d2 (op x0 x1) x1)))).trans ((congrArg (fun (h : M) => (i2 h)) (e80 x0 x1)) : (i2 (d1 (d2 (op x0 x1) x1))) = (i2 x0)))
  have e135 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x1) := fun x0 x1 => (((e80 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d1 (d2 (op (op (op x0 x0) x1) x0) x0))).trans ((congrArg (fun (h : M) => (d1 h)) (e59 x0 x1 x0)) : (d1 (d2 (op (op (op x0 x0) x1) x0) x0)) = (d1 x1)))
  have e166 : ∀ (x0 : M), (i2 (op x0 x0)) = (d2 (d1 x0) x0) := fun x0 => (((e123 (op x0 x0) x0).symm : (i2 (op x0 x0)) = (d2 (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e17 x0)) : (d2 (op (op x0 x0) x0) x0) = (d2 (d1 x0) x0)))
  have e179 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e67 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e135 x1 x0).symm) : (d3 (d1 x0) x0) = (d3 (op (op x1 x1) x0) x0))).trans ((e56 (op x1 x1) x0) : (d3 (op (op x1 x1) x0) x0) = (op x1 x1)))
  have e182 : ∀ (x0 x1 : M), (i1 (op x0 x0) x1) = (d1 x1) := fun x0 x1 => ((((e115 (op x0 x0) x1).symm : (i1 (op x0 x0) x1) = (op (d1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e135 x0 (op x0 x0)).symm) : (op (d1 (op x0 x0)) x1) = (op (op (op x0 x0) (op x0 x0)) x1))).trans ((e135 (op x0 x0) x1) : (op (op (op x0 x0) (op x0 x0)) x1) = (d1 x1)))
  have e185 : ∀ (x0 x1 : M), (d3 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e179 x1 x0).symm) : (d3 (op x0 x0) x1) = (d3 (op x1 x1) x1)).trans ((e56 x1 x1) : (d3 (op x1 x1) x1) = x1))
  have e188 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (op x1 x1)) := fun x0 x1 => (((e179 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e135 x1 (op x1 x1)) : (op (op x1 x1) (op x1 x1)) = (d1 (op x1 x1))))
  have e192 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (d1 x1) x1) := fun x0 x1 => (((e30 (op x0 x0) x1).symm : (op x0 x0) = (d2 (i1 (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e182 x0 x1)) : (d2 (i1 (op x0 x0) x1) x1) = (d2 (d1 x1) x1)))
  have e211 : ∀ (x0 : M), (d1 (op x0 x0)) = (op x0 x0) := fun x0 => (((((e135 x0 (op x0 x0)).symm : (d1 (op x0 x0)) = (op (op x0 x0) (op x0 x0))).trans ((e67 (op x0 x0)).symm : (op (op x0 x0) (op x0 x0)) = (d3 (d1 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e188 x0 x0).symm) : (d3 (d1 (op x0 x0)) (op x0 x0)) = (d3 (op x0 x0) (op x0 x0)))).trans ((e185 x0 (op x0 x0)) : (d3 (op x0 x0) (op x0 x0)) = (op x0 x0)))
  have e218 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (i2 x1)) := fun x0 x1 => (((e192 x0 (i2 x1)) : (op x0 x0) = (d2 (d1 (i2 x1)) (i2 x1))).trans ((congrArg (fun (h : M) => (d2 h (i2 x1))) (e19 x1)) : (d2 (d1 (i2 x1)) (i2 x1)) = (d2 x1 (i2 x1))))
  have e240 : ∀ (x0 : M), (i2 (op x0 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e211 x0).symm) : (i2 (op x0 x0)) = (i2 (d1 (op x0 x0)))).trans ((e18 (op x0 x0)) : (i2 (d1 (op x0 x0))) = (op x0 x0)))
  have e249 : ∀ (x0 x1 : M), (d2 (d2 x0 (i2 x0)) x1) = (i2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e218 x1 x0).symm) : (d2 (d2 x0 (i2 x0)) x1) = (d2 (op x1 x1) x1)).trans ((e123 x1 x1) : (d2 (op x1 x1) x1) = (i2 x1)))
  have e250 : ∀ (x0 x1 : M), (op (d2 x0 (i2 x0)) x1) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e218 x0 x0).symm) : (op (d2 x0 (i2 x0)) x1) = (op (op x0 x0) x1)).trans ((e135 x0 x1) : (op (op x0 x0) x1) = (d1 x1)))
  have e290 : ∀ (x0 : M), (d2 (d1 x0) x0) = (op x0 x0) := fun x0 => (((e166 x0).symm : (d2 (d1 x0) x0) = (i2 (op x0 x0))).trans ((e240 x0) : (i2 (op x0 x0)) = (op x0 x0)))
  have e353 : ∀ (x0 : M), (d1 (i1 x0 x0)) = (i2 x0) := fun x0 => ((((((congrArg (fun (h : M) => (d1 h)) (e115 x0 x0).symm) : (d1 (i1 x0 x0)) = (d1 (op (d1 x0) x0))).trans ((congrArg (fun (h : M) => (d1 (op h x0))) (e250 x0 x0).symm) : (d1 (op (d1 x0) x0)) = (d1 (op (op (d2 x0 (i2 x0)) x0) x0)))).trans ((e250 x0 (op (op (d2 x0 (i2 x0)) x0) x0)).symm : (d1 (op (op (d2 x0 (i2 x0)) x0) x0)) = (op (d2 x0 (i2 x0)) (op (op (d2 x0 (i2 x0)) x0) x0)))).trans ((e28 (d2 x0 (i2 x0)) x0) : (op (d2 x0 (i2 x0)) (op (op (d2 x0 (i2 x0)) x0) x0)) = (d2 (d2 x0 (i2 x0)) x0))).trans ((e249 x0 x0) : (d2 (d2 x0 (i2 x0)) x0) = (i2 x0)))
  have e362 : ∀ (x0 : M), (i1 x0 x0) = (i2 (i2 x0)) := fun x0 => (((e18 (i1 x0 x0)).symm : (i1 x0 x0) = (i2 (d1 (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (i2 h)) (e353 x0)) : (i2 (d1 (i1 x0 x0))) = (i2 (i2 x0))))
  have e382 : ∀ (x0 : M), (d2 (i2 (i2 x0)) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e362 x0).symm) : (d2 (i2 (i2 x0)) x0) = (d2 (i1 x0 x0) x0)).trans ((e30 x0 x0) : (d2 (i1 x0 x0) x0) = x0))
  have e500 : ∀ (x0 : M), (op (i2 (i2 x0)) x0) = (d1 x0) := fun x0 => ((((((e185 x0 (op (i2 (i2 x0)) x0)).symm : (op (i2 (i2 x0)) x0) = (d3 (op x0 x0) (op (i2 (i2 x0)) x0))).trans ((congrArg (fun (h : M) => (d3 (op x0 x0) (op h x0))) (e362 x0).symm) : (d3 (op x0 x0) (op (i2 (i2 x0)) x0)) = (d3 (op x0 x0) (op (i1 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (d3 (op x0 x0) (op h x0))) (e115 x0 x0).symm) : (d3 (op x0 x0) (op (i1 x0 x0) x0)) = (d3 (op x0 x0) (op (op (d1 x0) x0) x0)))).trans ((congrArg (fun (h : M) => (d3 h (op (op (d1 x0) x0) x0))) (e290 x0).symm) : (d3 (op x0 x0) (op (op (d1 x0) x0) x0)) = (d3 (d2 (d1 x0) x0) (op (op (d1 x0) x0) x0)))).trans ((e69 (d1 x0) x0) : (d3 (d2 (d1 x0) x0) (op (op (d1 x0) x0) x0)) = (d1 x0)))
  have e510 : ∀ (x0 : M), (op x0 x0) = (i2 (i2 x0)) := fun x0 => ((((e67 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e500 x0).symm) : (d3 (d1 x0) x0) = (d3 (op (i2 (i2 x0)) x0) x0))).trans ((e56 (i2 (i2 x0)) x0) : (d3 (op (i2 (i2 x0)) x0) x0) = (i2 (i2 x0))))
  have e516 : ∀ (x0 : M), (i2 x0) = x0 := fun x0 => ((((e123 x0 x0).symm : (i2 x0) = (d2 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e510 x0)) : (d2 (op x0 x0) x0) = (d2 (i2 (i2 x0)) x0))).trans ((e382 x0) : (d2 (i2 (i2 x0)) x0) = x0))
  have e517 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((((((e516 x0).symm : x0 = (i2 x0)).trans ((congrArg (fun (h : M) => (i2 h)) (e516 x0).symm) : (i2 x0) = (i2 (i2 x0)))).trans ((e510 x0).symm : (i2 (i2 x0)) = (op x0 x0))).trans ((e179 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e510 x1) : (op x1 x1) = (i2 (i2 x1)))).trans ((congrArg (fun (h : M) => (i2 h)) (e516 x1)) : (i2 (i2 x1)) = (i2 x1))).trans ((e516 x1) : (i2 x1) = x1))
  intro ua ub
  exact (e517 ua ua).symm.trans (e517 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op x0 (op (op x0 x2) x2))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

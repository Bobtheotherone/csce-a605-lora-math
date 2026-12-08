import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op (op x0 x2) x2) x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op (op x0 x2) x2) x0)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c900 c910) c910) c900) = (op (op (op c901 c910) c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op (op x1 x2) x2) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op (op x1 x2) x2) x1)) x2) = x1)
    have s2_4 : (op (op (op c900 c910) c910) c900) = (op (op (op c901 c910) c910) c901) := (hyp : (op (op (op c900 c910) c910) c900) = (op (op (op c901 c910) c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op (op c900 c900) (op (op (op c900 c910) c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) h) c910)) s2_4) : (op (op (op c900 c900) (op (op (op c900 c910) c910) c900)) c910) = (op (op (op c900 c900) (op (op (op c901 c910) c910) c901)) c910))).trans ((s2_3 c900 c901 c910) : (op (op (op c900 c900) (op (op (op c901 c910) c910) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x1) x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x1) x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x1) x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op x0 x1) x1) x0) x1) x0 (e2 x1 (op (op (op x0 x1) x1) x0))
  have j4 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op (op x1 x2) x2) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op (op x1 x2) x2) x1)) x2) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (op (i1 x0 x1) x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (op (i1 x0 x1) x1) x1) (i1 x0 x1)) = x0)
    have s4_8 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (s4_6 x1 x2).symm) : (op (op (op x0 x0) x1) x2) = (op (op (op x0 x0) (op (op (op (i1 x1 x2) x2) x2) (i1 x1 x2))) x2)).trans ((s4_5 x0 (i1 x1 x2) x2) : (op (op (op x0 x0) (op (op (op (i1 x1 x2) x2) x2) (i1 x1 x2))) x2) = (i1 x1 x2)))
    have s4_21 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_15 c900 c900 x0).symm : (i1 c900 x0) = (op (op (op c900 c900) c900) x0)).trans ((congrArg (fun (h : M) => (op h x0)) s4_8) : (op (op (op c900 c900) c900) x0) = (op (op (op c901 c901) c901) x0))).trans ((s4_15 c901 c901 x0) : (op (op (op c901 c901) c901) x0) = (i1 c901 x0)))
    have s4_24 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (op (op (i1 c900 c900) c900) c900) (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op h c900) c900) (i1 c900 c900))) (s4_21 c900)) : (op (op (op (i1 c900 c900) c900) c900) (i1 c900 c900)) = (op (op (op (i1 c901 c900) c900) c900) (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op (op (op (i1 c901 c900) c900) c900) h)) (s4_21 c900)) : (op (op (op (i1 c901 c900) c900) c900) (i1 c900 c900)) = (op (op (op (i1 c901 c900) c900) c900) (i1 c901 c900)))).trans ((s4_6 c901 c900) : (op (op (op (i1 c901 c900) c900) c900) (i1 c901 c900)) = c901))
    exact (s4_24 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => j4 (i2 (op (op x0 x0) x0)) x0 (e4 (op (op x0 x0) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op (op x1 x2) x2) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op (op x1 x2) x2) x1)) x2) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x1) x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op (op x0 x1) x1) x0) x1) = x0)
  have e12 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => ((e5 x0) : (i2 (op (op x0 x0) x0)) = x0)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e16 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e16 x0)) : (i2 (d1 x0)) = (i2 (op (op x0 x0) x0))).trans ((e12 x0) : (i2 (op (op x0 x0) x0)) = x0))
  have e26 : ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) x1) x1) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op (op h x1) x1) h), (e10 h x1)⟩) (op (op (op (i1 x2 x1) x1) x1) (i1 x2 x1)) x2 (e10 (i1 x2 x1) x1)
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x1) x0) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x0), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x0) = (d2 x0 x1) := fun x0 x1 => ((e27 x0 x1).symm : (op (op (op x0 x1) x1) x0) = (d2 x0 x1))
  have e29 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e27 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op (op (op x0 x1) x1) x0) x1)).trans ((e10 x0 x1) : (i1 (op (op (op x0 x1) x1) x0) x1) = x0))
  have e30 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e27 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (op (op (op (i1 x0 x1) x1) x1) (i1 x0 x1))).trans ((e26 x1 x0) : (op (op (op (i1 x0 x1) x1) x1) (i1 x0 x1)) = x0))
  have e36 : ∀ (x0 : M), (op (d1 x0) x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e17 x0).symm) : (op (d1 x0) x0) = (op (op (op x0 x0) x0) x0)).trans ((e28 x0 x0) : (op (op (op x0 x0) x0) x0) = (d2 x0 x0)))
  have e47 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (d2 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (e28 x1 x2).symm) : (op (op (op x0 x0) (d2 x1 x2)) x2) = (op (op (op x0 x0) (op (op (op x1 x2) x2) x1)) x2)).trans ((e8 x0 x1 x2) : (op (op (op x0 x0) (op (op (op x1 x2) x2) x1)) x2) = x1))
  have e48 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (d2 (op x3 x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 x0) (d2 h x2)), (e47 x0 h x2)⟩) (op (op x0 x0) (d2 (op x3 x2) x2)) x3 (e47 x0 (op x3 x2) x2)
  obtain ⟨d3, e49⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x0) (d2 x0 x1)) := ⟨fun x0 x1 => (op (op x0 x0) (d2 x0 x1)), fun x0 x1 => rfl⟩
  have e52 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e49 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (op (op x0 x1) (op x0 x1)) (d2 (op x0 x1) x1))).trans ((e48 (op x0 x1) x1 x0) : (op (op (op x0 x1) (op x0 x1)) (d2 (op x0 x1) x1)) = x0))
  have e53 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d2 (op x1 x2) x2)) = x1 := fun x0 x1 x2 => ((e48 x0 x2 x1) : (op (op x0 x0) (d2 (op x1 x2) x2)) = x1)
  have e54 : ∀ (x0 x2 x3 : M), (d2 (op (op (op x0 x0) x3) x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x2)) (fun (h : M) => ⟨(d2 h x2), (e47 x0 h x2)⟩) (d2 (op (op (op x0 x0) x3) x2) x2) x3 (e47 x0 (op (op (op x0 x0) x3) x2) x2)
  have e55 : ∀ (x0 x1 x2 : M), (d2 (op (op (op x0 x0) x1) x2) x2) = x1 := fun x0 x1 x2 => ((e54 x0 x2 x1) : (d2 (op (op (op x0 x0) x1) x2) x2) = x1)
  have e56 : ∀ (x0 x1 : M), (op (d1 (d2 x0 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 (d2 x0 x1)).symm) : (op (d1 (d2 x0 x1)) x1) = (op (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) x1)).trans ((e47 (d2 x0 x1) x0 x1) : (op (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) x1) = x0))
  have e63 : ∀ (x0 : M), (d3 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e17 x0).symm) : (d3 (d1 x0) x0) = (d3 (op (op x0 x0) x0) x0)).trans ((e52 (op x0 x0) x0) : (d3 (op (op x0 x0) x0) x0) = (op x0 x0)))
  have e65 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d3 (d2 x0 x1) x0) := fun x0 x1 => (((e52 (op (op x0 x1) x1) x0).symm : (op (op x0 x1) x1) = (d3 (op (op (op x0 x1) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e28 x0 x1)) : (d3 (op (op (op x0 x1) x1) x0) x0) = (d3 (d2 x0 x1) x0)))
  have e66 : ∀ (x0 : M), (d3 (d2 x0 x0) x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e36 x0).symm) : (d3 (d2 x0 x0) x0) = (d3 (op (d1 x0) x0) x0)).trans ((e52 (d1 x0) x0) : (d3 (op (d1 x0) x0) x0) = (d1 x0)))
  have e76 : ∀ (x0 x1 : M), (d1 (d2 (op x0 x1) x1)) = x0 := fun x0 x1 => (((e17 (d2 (op x0 x1) x1)).symm : (d1 (d2 (op x0 x1) x1)) = (op (op (d2 (op x0 x1) x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e53 (d2 (op x0 x1) x1) x0 x1) : (op (op (d2 (op x0 x1) x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = x0))
  have e93 : ∀ (x0 : M), (d2 (d2 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e28 x0 x0).symm) : (d2 (d2 x0 x0) x0) = (d2 (op (op (op x0 x0) x0) x0) x0)).trans ((e55 x0 x0 x0) : (d2 (op (op (op x0 x0) x0) x0) x0) = x0))
  have e101 : ∀ (x0 : M), (i1 x0 x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e93 x0).symm) : (i1 x0 x0) = (i1 (d2 (d2 x0 x0) x0) x0)).trans ((e29 (d2 x0 x0) x0) : (i1 (d2 (d2 x0 x0) x0) x0) = (d2 x0 x0)))
  have e107 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h) x1)) (e30 x0 x1).symm) : (op (d1 x0) x1) = (op (d1 (d2 (i1 x0 x1) x1)) x1)).trans ((e56 (i1 x0 x1) x1) : (op (d1 (d2 (i1 x0 x1) x1)) x1) = (i1 x0 x1)))
  have e115 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (i2 x0) := fun x0 x1 => (((e18 (d2 (op x0 x1) x1)).symm : (d2 (op x0 x1) x1) = (i2 (d1 (d2 (op x0 x1) x1)))).trans ((congrArg (fun (h : M) => (i2 h)) (e76 x0 x1)) : (i2 (d1 (d2 (op x0 x1) x1))) = (i2 x0)))
  have e125 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x1) := fun x0 x1 => (((e76 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d1 (d2 (op (op (op x0 x0) x1) x0) x0))).trans ((congrArg (fun (h : M) => (d1 h)) (e55 x0 x1 x0)) : (d1 (d2 (op (op (op x0 x0) x1) x0) x0)) = (d1 x1)))
  have e146 : ∀ (x0 : M), (i2 (op x0 x0)) = (d2 (d1 x0) x0) := fun x0 => (((e115 (op x0 x0) x0).symm : (i2 (op x0 x0)) = (d2 (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e17 x0)) : (d2 (op (op x0 x0) x0) x0) = (d2 (d1 x0) x0)))
  have e158 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e63 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e125 x1 x0).symm) : (d3 (d1 x0) x0) = (d3 (op (op x1 x1) x0) x0))).trans ((e52 (op x1 x1) x0) : (d3 (op (op x1 x1) x0) x0) = (op x1 x1)))
  have e163 : ∀ (x0 x1 : M), (d3 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e158 x1 x0).symm) : (d3 (op x0 x0) x1) = (d3 (op x1 x1) x1)).trans ((e52 x1 x1) : (d3 (op x1 x1) x1) = x1))
  have e166 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (op x1 x1)) := fun x0 x1 => (((e158 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e125 x1 (op x1 x1)) : (op (op x1 x1) (op x1 x1)) = (d1 (op x1 x1))))
  have e192 : ∀ (x0 : M), (d1 (op x0 x0)) = (op x0 x0) := fun x0 => (((((e125 x0 (op x0 x0)).symm : (d1 (op x0 x0)) = (op (op x0 x0) (op x0 x0))).trans ((e63 (op x0 x0)).symm : (op (op x0 x0) (op x0 x0)) = (d3 (d1 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e166 x0 x0).symm) : (d3 (d1 (op x0 x0)) (op x0 x0)) = (d3 (op x0 x0) (op x0 x0)))).trans ((e163 x0 (op x0 x0)) : (d3 (op x0 x0) (op x0 x0)) = (op x0 x0)))
  have e222 : ∀ (x0 : M), (i2 (op x0 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e192 x0).symm) : (i2 (op x0 x0)) = (i2 (d1 (op x0 x0)))).trans ((e18 (op x0 x0)) : (i2 (d1 (op x0 x0))) = (op x0 x0)))
  have e271 : ∀ (x0 : M), (d2 (d1 x0) x0) = (op x0 x0) := fun x0 => (((e146 x0).symm : (d2 (d1 x0) x0) = (i2 (op x0 x0))).trans ((e222 x0) : (i2 (op x0 x0)) = (op x0 x0)))
  have e444 : ∀ (x0 : M), (op (d2 x0 x0) x0) = (d1 x0) := fun x0 => ((((((congrArg (fun (h : M) => (op h x0)) (e101 x0).symm) : (op (d2 x0 x0) x0) = (op (i1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e107 x0 x0).symm) : (op (i1 x0 x0) x0) = (op (op (d1 x0) x0) x0))).trans ((e65 (d1 x0) x0) : (op (op (d1 x0) x0) x0) = (d3 (d2 (d1 x0) x0) (d1 x0)))).trans ((congrArg (fun (h : M) => (d3 h (d1 x0))) (e271 x0)) : (d3 (d2 (d1 x0) x0) (d1 x0)) = (d3 (op x0 x0) (d1 x0)))).trans ((e163 x0 (d1 x0)) : (d3 (op x0 x0) (d1 x0)) = (d1 x0)))
  have e448 : ∀ (x0 : M), (op x0 x0) = (d2 x0 x0) := fun x0 => ((((e63 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e444 x0).symm) : (d3 (d1 x0) x0) = (d3 (op (d2 x0 x0) x0) x0))).trans ((e52 (d2 x0 x0) x0) : (d3 (op (d2 x0 x0) x0) x0) = (d2 x0 x0)))
  have e451 : ∀ (x0 : M), (d1 x0) = x0 := fun x0 => ((((e66 x0).symm : (d1 x0) = (d3 (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e448 x0).symm) : (d3 (d2 x0 x0) x0) = (d3 (op x0 x0) x0))).trans ((e52 x0 x0) : (d3 (op x0 x0) x0) = x0))
  have e454 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x1 x1) := fun x0 x1 => ((((e448 x0).symm : (d2 x0 x0) = (op x0 x0)).trans ((e158 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e448 x1) : (op x1 x1) = (d2 x1 x1)))
  have e456 : ∀ (x0 x1 : M), (d2 (d2 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e454 x1 x0).symm) : (d2 (d2 x0 x0) x1) = (d2 (d2 x1 x1) x1)).trans ((e93 x1) : (d2 (d2 x1 x1) x1) = x1))
  have e458 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e454 x1 x0).symm) : (op (d2 x0 x0) x1) = (op (d2 x1 x1) x1)).trans ((e444 x1) : (op (d2 x1 x1) x1) = (d1 x1))).trans ((e451 x1) : (d1 x1) = x1))
  have e463 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => ((((((e458 x1 (d2 x0 x0)).symm : (d2 x0 x0) = (op (d2 x1 x1) (d2 x0 x0))).trans ((congrArg (fun (h : M) => (op h (d2 x0 x0))) (e448 x1).symm) : (op (d2 x1 x1) (d2 x0 x0)) = (op (op x1 x1) (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (op (op h x1) (d2 x0 x0))) (e458 x0 x1).symm) : (op (op x1 x1) (d2 x0 x0)) = (op (op (op (d2 x0 x0) x1) x1) (d2 x0 x0)))).trans ((e28 (d2 x0 x0) x1) : (op (op (op (d2 x0 x0) x1) x1) (d2 x0 x0)) = (d2 (d2 x0 x0) x1))).trans ((e456 x0 x1) : (d2 (d2 x0 x0) x1) = x1))
  intro ua ub
  exact (e463 ua ua).symm.trans (e463 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op (op x0 x2) x2) x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

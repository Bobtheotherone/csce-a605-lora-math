import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) x1) (op x1 (op (op x2 x3) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) x1) (op x1 (op (op x2 x3) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op x2 x3) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op x2 x3) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op c910 c910) (op (op (op c900 c910) c910) (op c910 (op (op c900 c900) c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op (op h c910) (op c910 (op (op c900 c900) c910))))) s2_4) : (op (op c910 c910) (op (op (op c900 c910) c910) (op c910 (op (op c900 c900) c910)))) = (op (op c910 c910) (op (op (op c901 c910) c910) (op c910 (op (op c900 c900) c910)))))).trans ((s2_3 c910 c901 c900 c900) : (op (op c910 c910) (op (op (op c901 c910) c910) (op c910 (op (op c900 c900) c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op x2 x3) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op x2 x3) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_8 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op h x0))))) (s4_6 x2 x0).symm) : (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op x2 x0)))) = (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op (i1 x2 x0) x0) x0))))).trans ((s4_5 x0 x1 (i1 x2 x0) x0) : (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op (i1 x2 x0) x0) x0)))) = x1))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 h)))) (s4_6 x2 x0).symm) : (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 x2))) = (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (i1 x2 x0) x0))))).trans ((s4_11 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (i1 x2 x0) x0)))) = x1))
    have s4_20 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op x0 x2))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op h x0) (op x0 x2)))) (s4_6 x1 x0).symm) : (op (op x0 x0) (op (op x1 x0) (op x0 x2))) = (op (op x0 x0) (op (op (op (i1 x1 x0) x0) x0) (op x0 x2)))).trans ((s4_15 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op (op (op (i1 x1 x0) x0) x0) (op x0 x2))) = (i1 x1 x0)))
    have s4_25 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x0 x2))) = (i1 (i1 x1 x0) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x0 x2)))) (s4_6 x1 x0).symm) : (op (op x0 x0) (op x1 (op x0 x2))) = (op (op x0 x0) (op (op (i1 x1 x0) x0) (op x0 x2)))).trans ((s4_20 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op (op (i1 x1 x0) x0) (op x0 x2))) = (i1 (i1 x1 x0) x0)))
    have s4_40 : (i1 (i1 c900 c910) c910) = (i1 (i1 c901 c910) c910) := ((((s4_25 c910 c900 c900).symm : (i1 (i1 c900 c910) c910) = (op (op c910 c910) (op c900 (op c910 c900)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) h)) s4_8) : (op (op c910 c910) (op c900 (op c910 c900))) = (op (op c910 c910) (op c901 (op c910 c901))))).trans ((s4_25 c910 c901 c901) : (op (op c910 c910) (op c901 (op c910 c901))) = (i1 (i1 c901 c910) c910)))
    have s4_46 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_6 (i1 c900 c910) c910).symm : (i1 c900 c910) = (op (i1 (i1 c900 c910) c910) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s4_40) : (op (i1 (i1 c900 c910) c910) c910) = (op (i1 (i1 c901 c910) c910) c910))).trans ((s4_6 (i1 c901 c910) c910) : (op (i1 (i1 c901 c910) c910) c910) = (i1 c901 c910)))
    have s4_47 : c900 = c901 := ((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s4_46) : (op (i1 c900 c910) c910) = (op (i1 c901 c910) c910))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) c910) = c901))
    exact (s4_47 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x0)) x1) x0 (e4 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op x2 x3) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op x2 x3) x0)))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) (i1 x1 x0))) (e7 x1 x0).symm) : (i2 (op x0 x1) (i1 x1 x0)) = (i2 (op x0 (op (i1 x1 x0) x0)) (i1 x1 x0))).trans ((e10 x0 (i1 x1 x0)) : (i2 (op x0 (op (i1 x1 x0) x0)) (i1 x1 x0)) = x0))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 x0) x4) x0) x0) (op x0 (op (op x2 x3) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op (op h x0) x0) (op x0 (op (op x2 x3) x0))), (e6 x0 h x2 x3)⟩) (op (op (op (op (op x0 x0) x4) x0) x0) (op x0 (op (op x2 x3) x0))) x4 (e6 x0 (op (op x0 x0) x4) x2 x3)
  obtain ⟨d1, e19⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x1) (op x1 (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) (op x1 (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e19 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op x1 x1) x0))))).trans ((e6 x0 x1 x1 x1) : (op (op x0 x0) (op (op (op x1 x0) x0) (op x0 (op (op x1 x1) x0)))) = x1))
  have e22 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e19 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op (op x0 x0) x1) x0) x0) (op x0 (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0)))).trans ((e18 x0 (op (op x0 x0) x1) (op (op x0 x0) x1) x1) : (op (op (op (op (op x0 x0) x1) x0) x0) (op x0 (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0))) = x1))
  have e23 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) x1) x0) x0) (op x0 (op (op x2 x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e18 x0 x2 x3 x1) : (op (op (op (op (op x0 x0) x1) x0) x0) (op x0 (op (op x2 x3) x0))) = x1)
  have e36 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e21 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e38 : ∀ (x0 x1 : M), (i2 x0 (i1 (d1 x0 x1) (op x1 x1))) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 (d1 x0 x1) (op x1 x1)))) (e21 x1 x0).symm) : (i2 x0 (i1 (d1 x0 x1) (op x1 x1))) = (i2 (op (op x1 x1) (d1 x0 x1)) (i1 (d1 x0 x1) (op x1 x1)))).trans ((e14 (op x1 x1) (d1 x0 x1)) : (i2 (op (op x1 x1) (d1 x0 x1)) (i1 (d1 x0 x1) (op x1 x1))) = (op x1 x1)))
  have e53 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e36 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e22 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  obtain ⟨d2, e78⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e80 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e78 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (i1 x0 (d1 x0 x1)) x0) x1)).trans ((e53 x0 x1 x0) : (d1 (op (i1 x0 (d1 x0 x1)) x0) x1) = x0))
  have e85 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e80 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d2 x1 x0) x0))).trans ((e21 x0 (d2 x1 x0)) : (op (op x0 x0) (d1 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e218 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d2 x0 x1) x1) x1) (op x1 (op (op x2 x3) x1))) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) (op x1 (op (op x2 x3) x1)))) (e85 x1 x0).symm) : (op (op (op (d2 x0 x1) x1) x1) (op x1 (op (op x2 x3) x1))) = (op (op (op (op (op x1 x1) x0) x1) x1) (op x1 (op (op x2 x3) x1)))).trans ((e23 x1 x0 x2 x3) : (op (op (op (op (op x1 x1) x0) x1) x1) (op x1 (op (op x2 x3) x1))) = x0))
  have e219 : ∀ (x1 x2 x3 x4 : M), (op (op (d2 (op x4 (op x1 (op (op x2 x3) x1))) x1) x1) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 (op (op x2 x3) x1)))) (fun (h : M) => ⟨(op (op (d2 h x1) x1) x1), (e218 h x1 x2 x3)⟩) (op (op (d2 (op x4 (op x1 (op (op x2 x3) x1))) x1) x1) x1) x4 (e218 (op x4 (op x1 (op (op x2 x3) x1))) x1 x2 x3)
  have e220 : ∀ (x0 x1 x2 x3 : M), (op (op (d2 (op x0 (op x1 (op (op x2 x3) x1))) x1) x1) x1) = x0 := fun x0 x1 x2 x3 => ((e219 x1 x2 x3 x0) : (op (op (d2 (op x0 (op x1 (op (op x2 x3) x1))) x1) x1) x1) = x0)
  have e227 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = (i2 x0 x1) := fun x0 x1 => (((e10 (op (op (d2 x0 x1) x1) x1) x1).symm : (op (op (d2 x0 x1) x1) x1) = (i2 (op (op (op (d2 x0 x1) x1) x1) (op x1 (op (op (d2 x0 x1) x1) x1))) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e218 x0 x1 (d2 x0 x1) x1)) : (i2 (op (op (op (d2 x0 x1) x1) x1) (op x1 (op (op (d2 x0 x1) x1) x1))) x1) = (i2 x0 x1)))
  have e244 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (i1 (i2 x0 x1) x1) := fun x0 x1 => (((e8 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (i1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e227 x0 x1)) : (i1 (op (op (d2 x0 x1) x1) x1) x1) = (i1 (i2 x0 x1) x1)))
  have e287 : ∀ (x0 x1 x2 x3 : M), (i2 (op x0 (op x1 (op (op x2 x3) x1))) x1) = x0 := fun x0 x1 x2 x3 => ((((e7 (i2 (op x0 (op x1 (op (op x2 x3) x1))) x1) x1).symm : (i2 (op x0 (op x1 (op (op x2 x3) x1))) x1) = (op (i1 (i2 (op x0 (op x1 (op (op x2 x3) x1))) x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e244 (op x0 (op x1 (op (op x2 x3) x1))) x1).symm) : (op (i1 (i2 (op x0 (op x1 (op (op x2 x3) x1))) x1) x1) x1) = (op (op (d2 (op x0 (op x1 (op (op x2 x3) x1))) x1) x1) x1))).trans ((e220 x0 x1 x2 x3) : (op (op (d2 (op x0 (op x1 (op (op x2 x3) x1))) x1) x1) x1) = x0))
  have e288 : ∀ (x1 x2 x3 x4 : M), (op (i2 x4 x1) (op x1 (op (op x2 x3) x1))) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(op h (op x1 (op (op x2 x3) x1))), (e287 h x1 x2 x3)⟩) (op (i2 x4 x1) (op x1 (op (op x2 x3) x1))) x4 (e287 (i2 x4 x1) x1 x2 x3)
  obtain ⟨d3, e289⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op x1 (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e291 : ∀ (x0 x1 : M), (i2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e289 x0 x1)) : (i2 (d3 x0 x1) x1) = (i2 (op x0 (op x1 (op (op x0 x0) x1))) x1)).trans ((e287 x0 x1 x0 x0) : (i2 (op x0 (op x1 (op (op x0 x0) x1))) x1) = x0))
  have e292 : ∀ (x0 x1 : M), (d3 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((e289 (i2 x0 x1) x1) : (d3 (i2 x0 x1) x1) = (op (i2 x0 x1) (op x1 (op (op (i2 x0 x1) (i2 x0 x1)) x1)))).trans ((e288 x1 (i2 x0 x1) (i2 x0 x1) x0) : (op (i2 x0 x1) (op x1 (op (op (i2 x0 x1) (i2 x0 x1)) x1))) = x0))
  have e295 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 (op x2 x1))) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 (op x1 (op h x1))) x1)) (e7 x2 x0).symm) : (i2 (op x0 (op x1 (op x2 x1))) x1) = (i2 (op x0 (op x1 (op (op (i1 x2 x0) x0) x1))) x1)).trans ((e287 x0 x1 (i1 x2 x0) x0) : (i2 (op x0 (op x1 (op (op (i1 x2 x0) x0) x1))) x1) = x0))
  have e322 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d3 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e291 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (i2 (d3 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 (i2 (d3 x0 x1) x1)))) (e291 x0 x1).symm) : (op x0 (op x1 (i2 (d3 x0 x1) x1))) = (op (i2 (d3 x0 x1) x1) (op x1 (i2 (d3 x0 x1) x1))))).trans ((e9 (d3 x0 x1) x1) : (op (i2 (d3 x0 x1) x1) (op x1 (i2 (d3 x0 x1) x1))) = (d3 x0 x1)))
  have e414 : ∀ (x0 x1 x2 : M), (i2 (op x0 (d3 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 h) x1)) (e322 x1 x2).symm) : (i2 (op x0 (d3 x1 x2)) x1) = (i2 (op x0 (op x1 (op x2 x1))) x1)).trans ((e295 x0 x1 x2) : (i2 (op x0 (op x1 (op x2 x1))) x1) = x0))
  have e415 : ∀ (x1 x2 x3 : M), (op (i2 x3 x1) (d3 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(op h (d3 x1 x2)), (e414 h x1 x2)⟩) (op (i2 x3 x1) (d3 x1 x2)) x3 (e414 (i2 x3 x1) x1 x2)
  have e416 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1) (d3 x1 x2)) = x0 := fun x0 x1 x2 => ((e415 x1 x2 x0) : (op (i2 x0 x1) (d3 x1 x2)) = x0)
  have e427 : ∀ (x0 x1 x2 : M), (i2 (op x0 x1) (i2 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 h) (i2 x1 x2))) (e292 x1 x2).symm) : (i2 (op x0 x1) (i2 x1 x2)) = (i2 (op x0 (d3 (i2 x1 x2) x2)) (i2 x1 x2))).trans ((e414 x0 (i2 x1 x2) x2) : (i2 (op x0 (d3 (i2 x1 x2) x2)) (i2 x1 x2)) = x0))
  have e447 : ∀ (x0 x1 x2 : M), (op (i2 x0 (i2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 (i2 x1 x2)) h)) (e292 x1 x2).symm) : (op (i2 x0 (i2 x1 x2)) x1) = (op (i2 x0 (i2 x1 x2)) (d3 (i2 x1 x2) x2))).trans ((e416 x0 (i2 x1 x2) x2) : (op (i2 x0 (i2 x1 x2)) (d3 (i2 x1 x2) x2)) = x0))
  have e469 : ∀ (x0 x1 x2 : M), (i2 (op x0 x1) (op x2 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 x1) h)) (e38 x1 x2).symm) : (i2 (op x0 x1) (op x2 x2)) = (i2 (op x0 x1) (i2 x1 (i1 (d1 x1 x2) (op x2 x2))))).trans ((e427 x0 x1 (i1 (d1 x1 x2) (op x2 x2))) : (i2 (op x0 x1) (i2 x1 (i1 (d1 x1 x2) (op x2 x2)))) = x0))
  have e524 : ∀ (x0 x1 x2 : M), (op (i2 x0 (op x1 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 h) x2)) (e38 x2 x1).symm) : (op (i2 x0 (op x1 x1)) x2) = (op (i2 x0 (i2 x2 (i1 (d1 x2 x1) (op x1 x1)))) x2)).trans ((e447 x0 x2 (i1 (d1 x2 x1) (op x1 x1))) : (op (i2 x0 (i2 x2 (i1 (d1 x2 x1) (op x1 x1)))) x2) = x0))
  have e676 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e469 x0 x2 x0).symm) : (op x0 x1) = (op (i2 (op x0 x2) (op x0 x0)) x1)).trans ((e524 (op x0 x2) x0 x1) : (op (i2 (op x0 x2) (op x0 x0)) x1) = (op x0 x2)))
  have e720 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e85 x1 x0).symm : (d2 x0 x1) = (op (op x1 x1) x0)).trans ((e676 (op x1 x1) x0 x2) : (op (op x1 x1) x0) = (op (op x1 x1) x2))).trans ((e85 x1 x2) : (op (op x1 x1) x2) = (d2 x2 x1)))
  have e736 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e80 x0 x0).symm : x0 = (d1 (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e720 x1 x0 x0).symm) : (d1 (d2 x0 x0) x0) = (d1 (d2 x1 x0) x0))).trans ((e80 x1 x0) : (d1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e736 ua ua).symm.trans (e736 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) x1) (op x1 (op x1 x0))) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) x1) (op x1 (op x1 x0))) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

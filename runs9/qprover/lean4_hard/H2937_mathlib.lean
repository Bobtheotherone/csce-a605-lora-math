import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : ∀ (x0 : M), (op (op (op (op x0 (op c910 c901)) (op x0 (op x0 c900))) x0) (op x0 x0)) = c900 := fun x0 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 (op x0 c900))) x0) (op x0 x0))) s2_4.symm) : (op (op (op (op x0 (op c910 c901)) (op x0 (op x0 c900))) x0) (op x0 x0)) = (op (op (op (op x0 (op c910 c900)) (op x0 (op x0 c900))) x0) (op x0 x0))).trans ((s2_3 x0 c910 c900) : (op (op (op (op x0 (op c910 c900)) (op x0 (op x0 c900))) x0) (op x0 x0)) = c900))
    have s2_8 : c900 = c901 := ((((s2_5 c910).symm : c900 = (op (op (op (op c910 (op c910 c901)) (op c910 (op c910 c900))) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c910 c901)) (op c910 h)) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c910 c901)) (op c910 (op c910 c900))) c910) (op c910 c910)) = (op (op (op (op c910 (op c910 c901)) (op c910 (op c910 c901))) c910) (op c910 c910)))).trans ((s2_3 c910 c910 c901) : (op (op (op (op c910 (op c910 c901)) (op c910 (op c910 c901))) c910) (op c910 c910)) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c911 c900)) (op c910 (op c910 c900))) = (op (op c910 (op c911 c901)) (op c910 (op c910 c901))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
    have s4_8 : (op (op c910 (op c911 c900)) (op c910 (op c910 c900))) = (op (op c910 (op c911 c901)) (op c910 (op c910 c901))) := (hyp : (op (op c910 (op c911 c900)) (op c910 (op c910 c900))) = (op (op c910 (op c911 c901)) (op c910 (op c910 c901))))
    have s4_53 : c900 = c901 := ((((s4_5 c910 c911 c900).symm : c900 = (op (op (op (op c910 (op c911 c900)) (op c910 (op c910 c900))) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (op c910 c910))) s4_8) : (op (op (op (op c910 (op c911 c900)) (op c910 (op c910 c900))) c910) (op c910 c910)) = (op (op (op (op c910 (op c911 c901)) (op c910 (op c910 c901))) c910) (op c910 c910)))).trans ((s4_5 c910 c911 c901) : (op (op (op (op c910 (op c911 c901)) (op c910 (op c910 c901))) c910) (op c910 c910)) = c901))
    exact (s4_53 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x2 (i2 x3 x1 x2))) (op x1 (op x1 (i2 x3 x1 x2)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x2 x0)) (op x1 (op x1 x0)))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x2 x0)) (op x1 (op x1 x0)))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1 x2) x0 (e4 x1 x2 (op (op x1 (op x2 x0)) (op x1 (op x1 x0))))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) x0 x1) = x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) := ⟨fun x0 x1 x2 => (op (op x1 (op x2 x0)) (op x1 (op x1 x0))), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e14 x2 x0 x1).symm : (op (op x0 (op x1 x2)) (op x0 (op x0 x2))) = (d1 x2 x0 x1))
  have e16 : ∀ (x0 x1 x2 : M), (i2 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 x2)) (e14 x0 x1 x2)) : (i2 (d1 x0 x1 x2) x1 x2) = (i2 (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1 x2)).trans ((e10 x1 x2 x0) : (i2 (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1 x2) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x1 (op x2 x0))) = (op x1 (op x1 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 (op x2 x0)))) (e15 x1 x2 x0).symm) : (i1 (d1 x0 x1 x2) (op x1 (op x2 x0))) = (i1 (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) (op x1 (op x2 x0)))).trans ((e8 (op x1 (op x2 x0)) (op x1 (op x1 x0))) : (i1 (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) (op x1 (op x2 x0))) = (op x1 (op x1 x0))))
  have e28 : ∀ (x0 x1 x2 : M), (i1 (d1 (i1 x0 x1) x2 x1) (op x2 x0)) = (op x2 (op x2 (i1 x0 x1))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (d1 (i1 x0 x1) x2 x1) (op x2 h))) (e7 x1 x0).symm) : (i1 (d1 (i1 x0 x1) x2 x1) (op x2 x0)) = (i1 (d1 (i1 x0 x1) x2 x1) (op x2 (op x1 (i1 x0 x1))))).trans ((e24 (i1 x0 x1) x2 x1) : (i1 (d1 (i1 x0 x1) x2 x1) (op x2 (op x1 (i1 x0 x1)))) = (op x2 (op x2 (i1 x0 x1)))))
  have e215 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e15 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) x1) (op x1 x1)) = (op (op (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1) (op x1 x1))).trans ((e6 x1 x2 x0) : (op (op (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1) (op x1 x1)) = x0))
  have e216 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 (op x1 x1)) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e215 h x1 x2)⟩) (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x3 (e215 (op x3 (op x1 x1)) x1 x2)
  obtain ⟨d2, e217⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e219 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e217 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (d1 x0 x1 x0) x1) (op x1 x1))).trans ((e215 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) (op x1 x1)) = x0))
  have e220 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e217 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1)).trans ((e216 x1 (op x0 (op x1 x1)) x0) : (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1) = x0))
  have e222 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) (op x1 x1)) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) (op x1 x1))) (fun (h : M) => ⟨(d1 h x1 x2), (e215 h x1 x2)⟩) (d1 (op (op x3 x1) (op x1 x1)) x1 x2) x3 (e215 (op (op x3 x1) (op x1 x1)) x1 x2)
  have e223 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) (op x1 x1)) x1 x2) = x0 := fun x0 x1 x2 => ((e222 x1 x2 x0) : (d1 (op (op x0 x1) (op x1 x1)) x1 x2) = x0)
  have e248 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d2 x1 x0)) := fun x0 x1 => (((e8 (d2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d2 x1 x0))) (e219 x1 x0)) : (i1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0)) = (i1 x1 (d2 x1 x0))))
  have e273 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e220 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e215 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) (op x1 x1)) x1) = (d2 x0 x1)))
  have e329 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e215 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) (op x1 x1)) x1 x2)).trans ((e223 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) (op x1 x1)) x1 x2) = (d1 x0 x1 x3)))
  have e368 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (i1 x2 (d2 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e248 x1 x2).symm) : (op (d2 x0 x1) (i1 x2 (d2 x2 x1))) = (op (d2 x0 x1) (op x1 x1))).trans ((e219 x0 x1) : (op (d2 x0 x1) (op x1 x1)) = x0))
  have e370 : ∀ (x0 x1 x2 : M), (d2 (op x0 (i1 x1 (d2 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 h) x2)) (e248 x2 x1).symm) : (d2 (op x0 (i1 x1 (d2 x1 x2))) x2) = (d2 (op x0 (op x2 x2)) x2)).trans ((e220 x0 x2) : (d2 (op x0 (op x2 x2)) x2) = x0))
  have e373 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 (d2 x0 (op x1 x1))) x1 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e248 (op x1 x1) x0).symm) : (d1 (i1 x0 (d2 x0 (op x1 x1))) x1 x2) = (d1 (op (op x1 x1) (op x1 x1)) x1 x2)).trans ((e223 x1 x1 x2) : (d1 (op (op x1 x1) (op x1 x1)) x1 x2) = x1))
  have e376 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x1 x3)) (e329 x0 x1 x3 x2).symm) : (i2 (d1 x0 x1 x2) x1 x3) = (i2 (d1 x0 x1 x3) x1 x3)).trans ((e16 x0 x1 x3) : (i2 (d1 x0 x1 x3) x1 x3) = x0))
  have e418 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) (d1 x0 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 x0 x1 x2))) (e273 x0 x1 x2).symm) : (i1 (d2 x0 x1) (d1 x0 x1 x2)) = (i1 (op (d1 x0 x1 x2) x1) (d1 x0 x1 x2))).trans ((e8 (d1 x0 x1 x2) x1) : (i1 (op (d1 x0 x1 x2) x1) (d1 x0 x1 x2)) = x1))
  have e482 : ∀ (x1 x2 x3 : M), (op (d2 x3 x2) (i1 x1 (d2 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d2 x1 x2))), (e370 h x1 x2)⟩) (op (d2 x3 x2) (i1 x1 (d2 x1 x2))) x3 (e370 (d2 x3 x2) x1 x2)
  obtain ⟨d3, e483⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (i1 x0 (d2 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e485 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e483 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op x0 (i1 x0 (d2 x0 x1))) x1)).trans ((e370 x0 x0 x1) : (d2 (op x0 (i1 x0 (d2 x0 x1))) x1) = x0))
  have e486 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e483 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (d2 x0 x1) (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1)))).trans ((e482 (d2 x0 x1) x1 x0) : (op (d2 x0 x1) (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1))) = x0))
  have e497 : ∀ (x0 x1 x2 : M), (i1 x0 (d1 (d3 x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 (d3 x0 x1) x1 x2))) (e485 x0 x1).symm) : (i1 x0 (d1 (d3 x0 x1) x1 x2)) = (i1 (d2 (d3 x0 x1) x1) (d1 (d3 x0 x1) x1 x2))).trans ((e418 (d3 x0 x1) x1 x2) : (i1 (d2 (d3 x0 x1) x1) (d1 (d3 x0 x1) x1 x2)) = x1))
  have e498 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (d2 x1 x2))) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (d2 x1 x2)))) (e485 x0 x2).symm) : (op x0 (i1 x1 (d2 x1 x2))) = (op (d2 (d3 x0 x2) x2) (i1 x1 (d2 x1 x2)))).trans ((e368 (d3 x0 x2) x2 x1) : (op (d2 (d3 x0 x2) x2) (i1 x1 (d2 x1 x2))) = (d3 x0 x2)))
  obtain ⟨d4, e592⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (d3 x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (d3 x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e594 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e592 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d1 (d3 x0 x1) x1 x1))).trans ((e497 x0 x1 x1) : (i1 x0 (d1 (d3 x0 x1) x1 x1)) = x1))
  have e826 : ∀ (x0 x1 : M), (i1 x0 (op x0 x1)) = (op x0 (d3 x0 (op x0 x0))) := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 h (op x0 x1))) (e373 x1 x0 (d2 x1 (op x0 x0))).symm) : (i1 x0 (op x0 x1)) = (i1 (d1 (i1 x1 (d2 x1 (op x0 x0))) x0 (d2 x1 (op x0 x0))) (op x0 x1))).trans ((e28 x1 (d2 x1 (op x0 x0)) x0) : (i1 (d1 (i1 x1 (d2 x1 (op x0 x0))) x0 (d2 x1 (op x0 x0))) (op x0 x1)) = (op x0 (op x0 (i1 x1 (d2 x1 (op x0 x0))))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e498 x0 x1 (op x0 x0))) : (op x0 (op x0 (i1 x1 (d2 x1 (op x0 x0))))) = (op x0 (d3 x0 (op x0 x0)))))
  have e829 : ∀ (x0 x1 x2 : M), (i2 x0 x0 x1) = (i1 x2 (d2 x2 (op x0 x0))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x0 x1)) (e373 x2 x0 x0).symm) : (i2 x0 x0 x1) = (i2 (d1 (i1 x2 (d2 x2 (op x0 x0))) x0 x0) x0 x1)).trans ((e376 (i1 x2 (d2 x2 (op x0 x0))) x0 x0 x1) : (i2 (d1 (i1 x2 (d2 x2 (op x0 x0))) x0 x0) x0 x1) = (i1 x2 (d2 x2 (op x0 x0)))))
  have e1068 : ∀ (x0 x1 x2 : M), (op (d2 x0 (op x1 x1)) (i2 x1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 (op x1 x1)) h)) (e829 x1 x2 x0)) : (op (d2 x0 (op x1 x1)) (i2 x1 x1 x2)) = (op (d2 x0 (op x1 x1)) (i1 x0 (d2 x0 (op x1 x1))))).trans ((e7 (d2 x0 (op x1 x1)) x0) : (op (d2 x0 (op x1 x1)) (i1 x0 (d2 x0 (op x1 x1)))) = x0))
  have e1230 : ∀ (x1 x2 x3 : M), (d2 (op x3 (i2 x1 x1 x2)) (op x1 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (i2 x1 x1 x2))) (fun (h : M) => ⟨(d2 h (op x1 x1)), (e1068 h x1 x2)⟩) (d2 (op x3 (i2 x1 x1 x2)) (op x1 x1)) x3 (e1068 (op x3 (i2 x1 x1 x2)) x1 x2)
  have e1231 : ∀ (x0 x1 x2 : M), (d2 (op x0 (i2 x1 x1 x2)) (op x1 x1)) = x0 := fun x0 x1 x2 => ((e1230 x1 x2 x0) : (d2 (op x0 (i2 x1 x1 x2)) (op x1 x1)) = x0)
  obtain ⟨d5, e1256⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i2 x1 x1 x0)) := ⟨fun x0 x1 => (op x0 (i2 x1 x1 x0)), fun x0 x1 => rfl⟩
  have e1258 : ∀ (x0 x1 : M), (d2 (d5 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e1256 x0 x1)) : (d2 (d5 x0 x1) (op x1 x1)) = (d2 (op x0 (i2 x1 x1 x0)) (op x1 x1))).trans ((e1231 x0 x1 x0) : (d2 (op x0 (i2 x1 x1 x0)) (op x1 x1)) = x0))
  have e1292 : ∀ (x0 x1 : M), (d3 x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x1 x1))) (e1258 x0 x1).symm) : (d3 x0 (op x1 x1)) = (d3 (d2 (d5 x0 x1) (op x1 x1)) (op x1 x1))).trans ((e486 (d5 x0 x1) (op x1 x1)) : (d3 (d2 (d5 x0 x1) (op x1 x1)) (op x1 x1)) = (d5 x0 x1)))
  have e3253 : ∀ (x0 x1 : M), (op x0 (d5 x0 x0)) = (i1 x0 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e1292 x0 x0).symm) : (op x0 (d5 x0 x0)) = (op x0 (d3 x0 (op x0 x0)))).trans ((e826 x0 x1).symm : (op x0 (d3 x0 (op x0 x0))) = (i1 x0 (op x0 x1))))
  have e3254 : ∀ (x0 x1 : M), (i1 x0 x1) = (op x0 (d5 x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e7 x0 x1).symm) : (i1 x0 x1) = (i1 x0 (op x0 (i1 x1 x0)))).trans ((e3253 x0 (i1 x1 x0)).symm : (i1 x0 (op x0 (i1 x1 x0))) = (op x0 (d5 x0 x0))))
  have e3344 : ∀ (x0 x1 : M), (op x0 (d5 x0 x0)) = x1 := fun x0 x1 => (((e3254 x0 (d4 x1 x0)).symm : (op x0 (d5 x0 x0)) = (i1 x0 (d4 x1 x0))).trans ((e594 x0 x1) : (i1 x0 (d4 x1 x0)) = x1))
  intro ua ub
  exact (e3344 ua ua).symm.trans (e3344 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x0)) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

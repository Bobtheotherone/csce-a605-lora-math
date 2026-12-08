import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x1 x1)) (op (op (op x0 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x1 x1)) (op (op (op x0 x2) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1)
    have s2_4 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s2_5 : ∀ (x0 : M), (op (op c910 c910) (op (op c901 (op c910 c910)) (op (op (op c900 x0) c910) c910))) = c900 := fun x0 => (((congrArg (fun (h : M) => (op (op c910 c910) (op h (op (op (op c900 x0) c910) c910)))) s2_4.symm) : (op (op c910 c910) (op (op c901 (op c910 c910)) (op (op (op c900 x0) c910) c910))) = (op (op c910 c910) (op (op c900 (op c910 c910)) (op (op (op c900 x0) c910) c910)))).trans ((s2_3 c910 c900 x0) : (op (op c910 c910) (op (op c900 (op c910 c910)) (op (op (op c900 x0) c910) c910))) = c900))
    have s2_8 : c900 = c901 := ((((s2_5 (op c910 c910)).symm : c900 = (op (op c910 c910) (op (op c901 (op c910 c910)) (op (op (op c900 (op c910 c910)) c910) c910)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op (op c901 (op c910 c910)) (op (op h c910) c910)))) s2_4) : (op (op c910 c910) (op (op c901 (op c910 c910)) (op (op (op c900 (op c910 c910)) c910) c910))) = (op (op c910 c910) (op (op c901 (op c910 c910)) (op (op (op c901 (op c910 c910)) c910) c910))))).trans ((s2_3 c910 c901 (op c910 c910)) : (op (op c910 c910) (op (op c901 (op c910 c910)) (op (op (op c901 (op c910 c910)) c910) c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 (op c900 c900)) = (op c910 (op c901 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 x1)) = x0)
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x1) (op x0 x0)) (op (op x2 x0) x0))) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op (op x1 x1) (op x0 x0)) (op (op h x0) x0)))) (s4_5 x1 x2 x0).symm) : (op (op x0 x0) (op (op (op x1 x1) (op x0 x0)) (op (op x2 x0) x0))) = (op (op x0 x0) (op (op (op x1 x1) (op x0 x0)) (op (op (op (op x1 x1) (op (op x2 (op x1 x1)) (op (op (op x2 x0) x1) x1))) x0) x0)))).trans ((s4_5 x0 (op x1 x1) (op (op x2 (op x1 x1)) (op (op (op x2 x0) x1) x1))) : (op (op x0 x0) (op (op (op x1 x1) (op x0 x0)) (op (op (op (op x1 x1) (op (op x2 (op x1 x1)) (op (op (op x2 x0) x1) x1))) x0) x0))) = (op x1 x1)))
    have s4_23 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) (op x2 (op x0 x0)))) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) (op h (op x0 x0))))) (s4_6 x2 x0).symm) : (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) (op x2 (op x0 x0)))) = (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) (op (op (i1 x2 x0) (op x0 x0)) (op x0 x0))))).trans ((s4_13 (op x0 x0) x1 (i1 x2 x0)) : (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) (op (op (i1 x2 x0) (op x0 x0)) (op x0 x0)))) = (op x1 x1)))
    have s4_28 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) x2)) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) h))) (s4_6 x2 x0).symm) : (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) x2)) = (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) (op (i1 x2 x0) (op x0 x0))))).trans ((s4_23 x0 x1 (i1 x2 x0)) : (op (op (op x0 x0) (op x0 x0)) (op (op (op x1 x1) (op (op x0 x0) (op x0 x0))) (op (i1 x2 x0) (op x0 x0)))) = (op x1 x1)))
    have s4_33 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x0)) x1) = (op (op x0 x0) (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op x0 x0)) h)) (s4_5 (op (op x0 x0) (op x0 x0)) x1 x0).symm) : (op (op (op x0 x0) (op x0 x0)) x1) = (op (op (op x0 x0) (op x0 x0)) (op (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))) (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) (op (op (op x1 x0) (op (op x0 x0) (op x0 x0))) (op (op x0 x0) (op x0 x0))))))).trans ((s4_28 x0 (op x0 x0) (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) (op (op (op x1 x0) (op (op x0 x0) (op x0 x0))) (op (op x0 x0) (op x0 x0))))) : (op (op (op x0 x0) (op x0 x0)) (op (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))) (op (op x1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) (op (op (op x1 x0) (op (op x0 x0) (op x0 x0))) (op (op x0 x0) (op x0 x0)))))) = (op (op x0 x0) (op x0 x0))))
    have s4_43 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x0)) = x1 := fun x0 x1 => (((s4_33 x0 (op (op x1 (op (op x0 x0) (op x0 x0))) (op (op (op x1 x0) (op x0 x0)) (op x0 x0)))).symm : (op (op x0 x0) (op x0 x0)) = (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op (op x0 x0) (op x0 x0))) (op (op (op x1 x0) (op x0 x0)) (op x0 x0))))).trans ((s4_5 (op x0 x0) x1 x0) : (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op (op x0 x0) (op x0 x0))) (op (op (op x1 x0) (op x0 x0)) (op x0 x0)))) = x1))
    exact (((s4_43 c900 c900).symm : c900 = (op (op c900 c900) (op c900 c900))).trans ((s4_43 c900 c901) : (op (op c900 c900) (op c900 c900)) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (op (i2 x2 x1) (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x0 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x0 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 (op x0 x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 (op x0 x0)) x1) x0 (e4 x1 (op x1 (op x0 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op (op x1 x2) x0) x0))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 x1)) = x0)
  have e9 : ∀ (x0 x1 : M), (op x0 (op (i2 x1 x0) (i2 x1 x0))) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (op (i2 x1 x0) (i2 x1 x0))) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 (op x1 x1)) x0) = x1)
  have e14 : ∀ (x0 x2 : M), (op (i2 (op x0 x2) x0) (i2 (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 (op x0 h) x0)) (fun (h : M) => ⟨(op h h), (e10 x0 h)⟩) (op (i2 (op x0 x2) x0) (i2 (op x0 x2) x0)) x2 (e10 x0 (i2 (op x0 x2) x0))
  have e15 : ∀ (x0 x1 : M), (op (i2 (op x0 x1) x0) (i2 (op x0 x1) x0)) = x1 := fun x0 x1 => ((e14 x0 x1) : (op (i2 (op x0 x1) x0) (i2 (op x0 x1) x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 x0 x1))) (e7 x0 x1).symm) : (i2 x0 (i1 x0 x1)) = (i2 (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1))).trans ((e10 (i1 x0 x1) x1) : (i2 (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1)) = x1))
  have e20 : ∀ (x0 x1 x2 : M), (op (i1 x0 (i2 (op x1 x2) x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (i2 (op x1 x2) x1)) h)) (e15 x1 x2).symm) : (op (i1 x0 (i2 (op x1 x2) x1)) x2) = (op (i1 x0 (i2 (op x1 x2) x1)) (op (i2 (op x1 x2) x1) (i2 (op x1 x2) x1)))).trans ((e7 x0 (i2 (op x1 x2) x1)) : (op (i1 x0 (i2 (op x1 x2) x1)) (op (i2 (op x1 x2) x1) (i2 (op x1 x2) x1))) = x0))
  obtain ⟨d1, e25⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i1 x0 (i2 (op x0 x1) x0)) := ⟨fun x0 x1 => (i1 x0 (i2 (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (i1 x0 (i2 (op x0 x1) x0)) = (d1 x0 x1) := fun x0 x1 => ((e25 x0 x1).symm : (i1 x0 (i2 (op x0 x1) x0)) = (d1 x0 x1))
  have e27 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e25 x0 x1)) : (op (d1 x0 x1) x1) = (op (i1 x0 (i2 (op x0 x1) x0)) x1)).trans ((e20 x0 x0 x1) : (op (i1 x0 (i2 (op x0 x1) x0)) x1) = x0))
  have e40 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = (i2 x0 (d1 x0 x1)) := fun x0 x1 => (((e16 x0 (i2 (op x0 x1) x0)).symm : (i2 (op x0 x1) x0) = (i2 x0 (i1 x0 (i2 (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (i2 x0 h)) (e26 x0 x1)) : (i2 x0 (i1 x0 (i2 (op x0 x1) x0))) = (i2 x0 (d1 x0 x1))))
  have e15326 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op h x0) x0)))) (e9 x1 x2).symm) : (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op x2 x0) x0))) = (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op (op x1 (op (i2 x2 x1) (i2 x2 x1))) x0) x0)))).trans ((e6 x0 x1 (op (i2 x2 x1) (i2 x2 x1))) : (op (op x0 x0) (op (op x1 (op x0 x0)) (op (op (op x1 (op (i2 x2 x1) (i2 x2 x1))) x0) x0))) = x1))
  have e15355 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op (op x2 x0) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op (op x2 x0) x0)))) (e7 x1 x0).symm) : (op (op x0 x0) (op x1 (op (op x2 x0) x0))) = (op (op x0 x0) (op (op (i1 x1 x0) (op x0 x0)) (op (op x2 x0) x0)))).trans ((e15326 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op (op (i1 x1 x0) (op x0 x0)) (op (op x2 x0) x0))) = (i1 x1 x0)))
  have e15430 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x1 (op h x0)))) (e27 x2 x0).symm) : (op (op x0 x0) (op x1 (op x2 x0))) = (op (op x0 x0) (op x1 (op (op (d1 x2 x0) x0) x0)))).trans ((e15355 x0 x1 (d1 x2 x0)) : (op (op x0 x0) (op x1 (op (op (d1 x2 x0) x0) x0))) = (i1 x1 x0)))
  have e15457 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (i1 (i1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e7 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op (i1 x1 x0) (op x0 x0)))).trans ((e15430 x0 (i1 x1 x0) x0) : (op (op x0 x0) (op (i1 x1 x0) (op x0 x0))) = (i1 (i1 x1 x0) x0)))
  have e15463 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 x2)) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x1 h))) (e27 x2 x0).symm) : (op (op x0 x0) (op x1 x2)) = (op (op x0 x0) (op x1 (op (d1 x2 x0) x0)))).trans ((e15430 x0 x1 (d1 x2 x0)) : (op (op x0 x0) (op x1 (op (d1 x2 x0) x0))) = (i1 x1 x0)))
  have e16235 : ∀ (x0 x1 x2 : M), (i1 (i1 (op x0 x1) x2) x2) = (i1 x0 x2) := fun x0 x1 x2 => (((e15457 x2 (op x0 x1)).symm : (i1 (i1 (op x0 x1) x2) x2) = (op (op x2 x2) (op x0 x1))).trans ((e15463 x2 x0 x1) : (op (op x2 x2) (op x0 x1)) = (i1 x0 x2)))
  have e16237 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e7 (i1 (op x0 x1) x2) x2).symm : (i1 (op x0 x1) x2) = (op (i1 (i1 (op x0 x1) x2) x2) (op x2 x2))).trans ((congrArg (fun (h : M) => (op h (op x2 x2))) (e16235 x0 x1 x2)) : (op (i1 (i1 (op x0 x1) x2) x2) (op x2 x2)) = (op (i1 x0 x2) (op x2 x2)))).trans ((e7 x0 x2) : (op (i1 x0 x2) (op x2 x2)) = x0))
  have e16261 : ∀ (x0 x1 x2 : M), (i2 x0 (d1 x0 x1)) = x2 := fun x0 x1 x2 => ((((e40 x0 x1).symm : (i2 x0 (d1 x0 x1)) = (i2 (op x0 x1) x0)).trans ((congrArg (fun (h : M) => (i2 (op x0 x1) h)) (e16237 x0 x1 x2).symm) : (i2 (op x0 x1) x0) = (i2 (op x0 x1) (i1 (op x0 x1) x2)))).trans ((e16 (op x0 x1) x2) : (i2 (op x0 x1) (i1 (op x0 x1) x2)) = x2))
  intro ua ub
  exact (e16261 ua ua ua).symm.trans (e16261 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x0))) (op (op x1 x1) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x0))) (op (op x1 x1) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 (op x0 x0)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 (op x0 x0)))) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x2)))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x2)))) x2)) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (s2_3 (op x2 x2) x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op (op x2 x2) (op (op (op x2 x2) (op (op x2 x2) (op x0 (op x1 x1)))) x1)) (op x2 x2)))) x2)) x0)).trans ((s2_3 x0 (op (op x2 x2) (op (op (op x2 x2) (op (op x2 x2) (op x0 (op x1 x1)))) x1)) x2) : (op (op x0 (op (op x0 (op x0 (op (op (op x2 x2) (op (op (op x2 x2) (op (op x2 x2) (op x0 (op x1 x1)))) x1)) (op x2 x2)))) x2)) x0) = x2))
    have s2_6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) h) x3)) (op x0 (op (op x0 (op x0 x1)) x2)))) (s2_5 x0 x1 x2).symm) : (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op x0 (op (op x0 (op x0 x1)) x2)) x0)) x3)) (op x0 (op (op x0 (op x0 x1)) x2)))).trans ((s2_5 (op x0 (op (op x0 (op x0 x1)) x2)) x0 x3) : (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op (op x0 (op (op x0 (op x0 x1)) x2)) (op (op x0 (op (op x0 (op x0 x1)) x2)) x0)) x3)) (op x0 (op (op x0 (op x0 x1)) x2))) = x3))
    have s2_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op x0 x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op h x2)) (op x0 (op (op x0 (op x0 x1)) x0)))) (s2_5 x0 x1 x0).symm) : (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op x0 x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x2)) (op x0 (op (op x0 (op x0 x1)) x0)))).trans ((s2_6 x0 x1 x0 x2) : (op (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) x2)) (op x0 (op (op x0 (op x0 x1)) x0))) = x2))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c900)) (op c910 (op (op c910 (op c910 c900)) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c910 (op c910 c900)) c910)) h) (op c910 (op (op c910 (op c910 c900)) c910)))) s2_4) : (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c900)) (op c910 (op (op c910 (op c910 c900)) c910))) = (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c901)) (op c910 (op (op c910 (op c910 c900)) c910))))).trans ((s2_7 c910 c900 c901) : (op (op (op c910 (op (op c910 (op c910 c900)) c910)) (op c910 c901)) (op c910 (op (op c910 (op c910 c900)) c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x2)))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x2)))) x2)) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (s4_5 (op x2 x2) x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op (op (op x2 x2) (op (op (op x2 x2) (op (op x2 x2) (op x0 (op x1 x1)))) x1)) (op x2 x2)))) x2)) x0)).trans ((s4_5 x0 (op (op x2 x2) (op (op (op x2 x2) (op (op x2 x2) (op x0 (op x1 x1)))) x1)) x2) : (op (op x0 (op (op x0 (op x0 (op (op (op x2 x2) (op (op (op x2 x2) (op (op x2 x2) (op x0 (op x1 x1)))) x1)) (op x2 x2)))) x2)) x0) = x2))
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x0)) (s4_6 x0 x1).symm) : (op (op x0 (op (op x0 x1) x2)) x0) = (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0)).trans ((s4_11 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0) = x2))
    have s4_18 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (s4_6 x0 x1).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op x0 (i1 x1 x0)) x2)) x0)).trans ((s4_13 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (i1 x1 x0)) x2)) x0) = x2))
    have s4_21 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (s4_13 x0 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0)).trans ((s4_13 x0 (op (op x0 x0) x1) x0) : (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0) = x0))
    have s4_23 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s4_6 x1 x0).symm) : (op x0 x1) = (op (op x1 (i1 x0 x1)) x1)).trans ((s4_21 x1 (i1 x0 x1)) : (op (op x1 (i1 x0 x1)) x1) = x1))
    have s4_28 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((s4_23 x1 x0).symm : x0 = (op x1 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (s4_23 x0 x1).symm) : (op x1 x0) = (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (s4_23 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op x0 x1)) x0))).trans ((s4_18 x0 x0 x1) : (op (op x0 (op x0 x1)) x0) = x1))
    exact (((s4_28 c900 c900).symm : c900 = c900).trans ((s4_28 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x1)) x1) x0 (e4 x1 (op x0 (op x1 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x2)))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x2)))) x2)) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x1)) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (i2 x1 x0)) := fun x0 x1 => (((e8 (i2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (i2 x1 x0) (op x0 x0)) (i2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (i2 x1 x0))) (e9 x1 x0)) : (i1 (op (i2 x1 x0) (op x0 x0)) (i2 x1 x0)) = (i1 x1 (i2 x1 x0))))
  have e19 : ∀ (x0 x1 x2 : M), (i2 (op x0 (i1 x1 (i2 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 h) x2)) (e14 x2 x1).symm) : (i2 (op x0 (i1 x1 (i2 x1 x2))) x2) = (i2 (op x0 (op x2 x2)) x2)).trans ((e10 x0 x2) : (i2 (op x0 (op x2 x2)) x2) = x0))
  have e23 : ∀ (x1 x2 x3 : M), (op (i2 x3 x2) (i1 x1 (i2 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (i2 x1 x2))), (e19 h x1 x2)⟩) (op (i2 x3 x2) (i1 x1 (i2 x1 x2))) x3 (e19 (i2 x3 x2) x1 x2)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (i1 x0 (i2 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (i2 x0 x1))), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e24 x0 x1)) : (i2 (d1 x0 x1) x1) = (i2 (op x0 (i1 x0 (i2 x0 x1))) x1)).trans ((e19 x0 x0 x1) : (i2 (op x0 (i1 x0 (i2 x0 x1))) x1) = x0))
  have e27 : ∀ (x0 x1 : M), (d1 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((e24 (i2 x0 x1) x1) : (d1 (i2 x0 x1) x1) = (op (i2 x0 x1) (i1 (i2 x0 x1) (i2 (i2 x0 x1) x1)))).trans ((e23 (i2 x0 x1) x1 x0) : (op (i2 x0 x1) (i1 (i2 x0 x1) (i2 (i2 x0 x1) x1))) = x0))
  have e31 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e26 x0 x1).symm) : (op x0 (op x1 x1)) = (op (i2 (d1 x0 x1) x1) (op x1 x1))).trans ((e9 (d1 x0 x1) x1) : (op (i2 (d1 x0 x1) x1) (op x1 x1)) = (d1 x0 x1)))
  have e15515 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (d1 x1 x2))) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (e31 x1 x2).symm) : (op (op x0 (op (op x0 (op x0 (d1 x1 x2))) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x2)))) x2)) x0)).trans ((e6 x0 x1 x2) : (op (op x0 (op (op x0 (op x0 (op x1 (op x2 x2)))) x2)) x0) = x2))
  have e15522 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x2)) x0)) (e27 x1 x2).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 (d1 (i2 x1 x2) x2))) x2)) x0)).trans ((e15515 x0 (i2 x1 x2) x2) : (op (op x0 (op (op x0 (op x0 (d1 (i2 x1 x2) x2))) x2)) x0) = x2))
  have e15586 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x0)) (e7 x0 x1).symm) : (op (op x0 (op (op x0 x1) x2)) x0) = (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0)).trans ((e15522 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op x0 (i1 x1 x0))) x2)) x0) = x2))
  have e15679 : ∀ (x0 x1 x3 : M), (op x0 (op (op x0 x1) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op x0 x1) h)), (e15586 x0 x1 h)⟩) (op x0 (op (op x0 x1) (op x3 x0))) x3 (e15586 x0 x1 (op x3 x0))
  have e15680 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x2 x0))) = x2 := fun x0 x1 x2 => ((e15679 x0 x1 x2) : (op x0 (op (op x0 x1) (op x2 x0))) = x2)
  have e15729 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e15586 x0 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0)).trans ((e15586 x0 (op (op x0 x0) x1) x0) : (op (op x0 (op (op x0 (op (op x0 x0) x1)) x0)) x0) = x0))
  have e15860 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e7 x1 x0).symm) : (op x0 x1) = (op (op x1 (i1 x0 x1)) x1)).trans ((e15729 x1 (i1 x0 x1)) : (op (op x1 (i1 x0 x1)) x1) = x1))
  have e15885 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e15729 x0 x0).symm) : (op x0 x0) = (op x0 (op (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 (op (op x0 x0) h))) (e15729 x0 x1).symm) : (op x0 (op (op x0 x0) x0)) = (op x0 (op (op x0 x0) (op (op x0 x1) x0))))).trans ((e15680 x0 x0 (op x0 x1)) : (op x0 (op (op x0 x0) (op (op x0 x1) x0))) = (op x0 x1)))
  have e15888 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e15860 x0 x0).symm : x0 = (op x0 x0)).trans ((e15885 x0 x1) : (op x0 x0) = (op x0 x1))).trans ((e15860 x0 x1) : (op x0 x1) = x1))
  intro ua ub
  exact (e15888 ua ua).symm.trans (e15888 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x2 (op x0 x0)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

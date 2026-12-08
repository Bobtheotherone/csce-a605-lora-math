import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x1))) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x1))) (op x1 x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 (op c910 (op c900 c910))) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 (op c900 c910))) h) (op c910 c910))) s2_4) : (op (op (op c910 (op c910 (op c900 c910))) (op c910 c900)) (op c910 c910)) = (op (op (op c910 (op c910 (op c900 c910))) (op c910 c901)) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 (op c910 (op c900 c910))) (op c910 c901)) (op c910 c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_8 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x0))) x2) (op x0 x0)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 (op x1 x0))) h) (op x0 x0))) (s4_6 x0 x2).symm) : (op (op (op x0 (op x0 (op x1 x0))) x2) (op x0 x0)) = (op (op (op x0 (op x0 (op x1 x0))) (op x0 (i1 x2 x0))) (op x0 x0))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op (op x0 (op x0 (op x1 x0))) (op x0 (i1 x2 x0))) (op x0 x0)) = (i1 x2 x0)))
    have s4_15 : ∀ (x0 x1 x2 : M), (i1 (i1 x0 (op x1 (op x1 (op x2 x1)))) x1) = (op x0 (op x1 x1)) := fun x0 x1 x2 => (((s4_11 x1 x2 (i1 x0 (op x1 (op x1 (op x2 x1))))).symm : (i1 (i1 x0 (op x1 (op x1 (op x2 x1)))) x1) = (op (op (op x1 (op x1 (op x2 x1))) (i1 x0 (op x1 (op x1 (op x2 x1))))) (op x1 x1))).trans ((congrArg (fun (h : M) => (op h (op x1 x1))) (s4_6 (op x1 (op x1 (op x2 x1))) x0)) : (op (op (op x1 (op x1 (op x2 x1))) (i1 x0 (op x1 (op x1 (op x2 x1))))) (op x1 x1)) = (op x0 (op x1 x1))))
    have s4_23 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 (op x1 (op x2 x1)))) = (op x1 (op x0 (op x1 x1))) := fun x0 x1 x2 => (((s4_6 x1 (i1 x0 (op x1 (op x1 (op x2 x1))))).symm : (i1 x0 (op x1 (op x1 (op x2 x1)))) = (op x1 (i1 (i1 x0 (op x1 (op x1 (op x2 x1)))) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (s4_15 x0 x1 x2)) : (op x1 (i1 (i1 x0 (op x1 (op x1 (op x2 x1)))) x1)) = (op x1 (op x0 (op x1 x1)))))
    have s4_29 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 x0))) (op x0 (op x2 (op x0 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 (op x1 x0))) h)) (s4_23 x2 x0 x1).symm) : (op (op x0 (op x0 (op x1 x0))) (op x0 (op x2 (op x0 x0)))) = (op (op x0 (op x0 (op x1 x0))) (i1 x2 (op x0 (op x0 (op x1 x0)))))).trans ((s4_6 (op x0 (op x0 (op x1 x0))) x2) : (op (op x0 (op x0 (op x1 x0))) (i1 x2 (op x0 (op x0 (op x1 x0))))) = x2))
    have s4_32 : c900 = c901 := ((((s4_29 c910 c900 c900).symm : c900 = (op (op c910 (op c910 (op c900 c910))) (op c910 (op c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op (op c910 (op c910 (op c900 c910))) (op c910 h))) s4_8) : (op (op c910 (op c910 (op c900 c910))) (op c910 (op c900 (op c910 c910)))) = (op (op c910 (op c910 (op c900 c910))) (op c910 (op c901 (op c910 c910)))))).trans ((s4_29 c910 c900 c901) : (op (op c910 (op c910 (op c900 c910))) (op c910 (op c901 (op c910 c910)))) = c901))
    exact (s4_32 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x1)) x1) x0 (e4 x1 (op x0 (op x1 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x1)) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (i2 x1 x0)) := fun x0 x1 => (((e8 (i2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (i2 x1 x0) (op x0 x0)) (i2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (i2 x1 x0))) (e9 x1 x0)) : (i1 (op (i2 x1 x0) (op x0 x0)) (i2 x1 x0)) = (i1 x1 (i2 x1 x0))))
  have e17 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1) (i1 x2 (i2 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 x1) h)) (e14 x1 x2).symm) : (op (i2 x0 x1) (i1 x2 (i2 x2 x1))) = (op (i2 x0 x1) (op x1 x1))).trans ((e9 x0 x1) : (op (i2 x0 x1) (op x1 x1)) = x0))
  have e19 : ∀ (x0 x1 x2 : M), (i2 (op x0 (i1 x1 (i2 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 h) x2)) (e14 x2 x1).symm) : (i2 (op x0 (i1 x1 (i2 x1 x2))) x2) = (i2 (op x0 (op x2 x2)) x2)).trans ((e10 x0 x2) : (i2 (op x0 (op x2 x2)) x2) = x0))
  have e23 : ∀ (x1 x2 x3 : M), (op (i2 x3 x2) (i1 x1 (i2 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (i2 x1 x2))), (e19 h x1 x2)⟩) (op (i2 x3 x2) (i1 x1 (i2 x1 x2))) x3 (e19 (i2 x3 x2) x1 x2)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (i1 x0 (i2 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (i2 x0 x1))), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e24 x0 x1)) : (i2 (d1 x0 x1) x1) = (i2 (op x0 (i1 x0 (i2 x0 x1))) x1)).trans ((e19 x0 x0 x1) : (i2 (op x0 (i1 x0 (i2 x0 x1))) x1) = x0))
  have e27 : ∀ (x0 x1 : M), (d1 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((e24 (i2 x0 x1) x1) : (d1 (i2 x0 x1) x1) = (op (i2 x0 x1) (i1 (i2 x0 x1) (i2 (i2 x0 x1) x1)))).trans ((e23 (i2 x0 x1) x1 x0) : (op (i2 x0 x1) (i1 (i2 x0 x1) (i2 (i2 x0 x1) x1))) = x0))
  have e31 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e26 x0 x1).symm) : (op x0 (op x1 x1)) = (op (i2 (d1 x0 x1) x1) (op x1 x1))).trans ((e9 (d1 x0 x1) x1) : (op (i2 (d1 x0 x1) x1) (op x1 x1)) = (d1 x0 x1)))
  have e34 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (i2 x1 x2))) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (i2 x1 x2)))) (e26 x0 x2).symm) : (op x0 (i1 x1 (i2 x1 x2))) = (op (i2 (d1 x0 x2) x2) (i1 x1 (i2 x1 x2)))).trans ((e17 (d1 x0 x2) x2 x1) : (op (i2 (d1 x0 x2) x2) (i1 x1 (i2 x1 x2))) = (d1 x0 x2)))
  have e15515 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((e31 (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) x0).symm : (d1 (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) x0) = (op (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) (op x0 x0))).trans ((e6 x0 x1 x2) : (op (op (op x0 (op x0 (op x1 x0))) (op x0 x2)) (op x0 x0)) = x2))
  have e15523 : ∀ (x0 x1 : M), (d1 (op (op x0 (d1 x0 x0)) (op x0 x1)) x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 (op (op x0 h) (op x0 x1)) x0)) (e34 x0 x0 x0).symm) : (d1 (op (op x0 (d1 x0 x0)) (op x0 x1)) x0) = (d1 (op (op x0 (op x0 (i1 x0 (i2 x0 x0)))) (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d1 (op (op x0 (op x0 h)) (op x0 x1)) x0)) (e14 x0 x0).symm) : (d1 (op (op x0 (op x0 (i1 x0 (i2 x0 x0)))) (op x0 x1)) x0) = (d1 (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) x0))).trans ((e15515 x0 x0 x1) : (d1 (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) x0) = x1))
  have e15524 : ∀ (x0 x1 : M), (d1 (d1 (op x0 (op x0 (op x1 x0))) x0) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 h x0)) (e34 (op x0 (op x0 (op x1 x0))) x0 x0).symm) : (d1 (d1 (op x0 (op x0 (op x1 x0))) x0) x0) = (d1 (op (op x0 (op x0 (op x1 x0))) (i1 x0 (i2 x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 (op (op x0 (op x0 (op x1 x0))) h) x0)) (e14 x0 x0).symm) : (d1 (op (op x0 (op x0 (op x1 x0))) (i1 x0 (i2 x0 x0))) x0) = (d1 (op (op x0 (op x0 (op x1 x0))) (op x0 x0)) x0))).trans ((e15515 x0 x1 x0) : (d1 (op (op x0 (op x0 (op x1 x0))) (op x0 x0)) x0) = x0))
  have e15640 : ∀ (x0 : M), (d1 (d1 (op x0 (d1 x0 x0)) x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d1 h x0)) (e34 (op x0 (d1 x0 x0)) x0 x0).symm) : (d1 (d1 (op x0 (d1 x0 x0)) x0) x0) = (d1 (op (op x0 (d1 x0 x0)) (i1 x0 (i2 x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 (op (op x0 (d1 x0 x0)) h) x0)) (e14 x0 x0).symm) : (d1 (op (op x0 (d1 x0 x0)) (i1 x0 (i2 x0 x0))) x0) = (d1 (op (op x0 (d1 x0 x0)) (op x0 x0)) x0))).trans ((e15523 x0 x0) : (d1 (op (op x0 (d1 x0 x0)) (op x0 x0)) x0) = x0))
  have e15688 : ∀ (x0 : M), (d1 (op x0 (d1 x0 x0)) x0) = (i2 x0 x0) := fun x0 => (((e26 (d1 (op x0 (d1 x0 x0)) x0) x0).symm : (d1 (op x0 (d1 x0 x0)) x0) = (i2 (d1 (d1 (op x0 (d1 x0 x0)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e15640 x0)) : (i2 (d1 (d1 (op x0 (d1 x0 x0)) x0) x0) x0) = (i2 x0 x0)))
  have e15723 : ∀ (x0 : M), (op x0 (d1 x0 x0)) = (i2 (i2 x0 x0) x0) := fun x0 => (((e26 (op x0 (d1 x0 x0)) x0).symm : (op x0 (d1 x0 x0)) = (i2 (d1 (op x0 (d1 x0 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e15688 x0)) : (i2 (d1 (op x0 (d1 x0 x0)) x0) x0) = (i2 (i2 x0 x0) x0)))
  have e15798 : ∀ (x0 x1 : M), (d1 (op (i2 (i2 x0 x0) x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h (op x0 x1)) x0)) (e15723 x0).symm) : (d1 (op (i2 (i2 x0 x0) x0) (op x0 x1)) x0) = (d1 (op (op x0 (d1 x0 x0)) (op x0 x1)) x0)).trans ((e15523 x0 x1) : (d1 (op (op x0 (d1 x0 x0)) (op x0 x1)) x0) = x1))
  have e15799 : ∀ (x0 x2 : M), (op (i2 (i2 x0 x0) x0) (op x0 (d1 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(op (i2 (i2 x0 x0) x0) (op x0 h)), (e15798 x0 h)⟩) (op (i2 (i2 x0 x0) x0) (op x0 (d1 x2 x0))) x2 (e15798 x0 (d1 x2 x0))
  have e15800 : ∀ (x0 x1 : M), (op (i2 (i2 x0 x0) x0) (op x0 (d1 x1 x0))) = x1 := fun x0 x1 => ((e15799 x0 x1) : (op (i2 (i2 x0 x0) x0) (op x0 (d1 x1 x0))) = x1)
  have e15891 : ∀ (x0 : M), (op (i2 (i2 x0 x0) x0) (i2 (i2 x0 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (i2 (i2 x0 x0) x0) h)) (e15723 x0).symm) : (op (i2 (i2 x0 x0) x0) (i2 (i2 x0 x0) x0)) = (op (i2 (i2 x0 x0) x0) (op x0 (d1 x0 x0)))).trans ((e15800 x0 x0) : (op (i2 (i2 x0 x0) x0) (op x0 (d1 x0 x0))) = x0))
  have e16128 : ∀ (x0 x1 : M), (i1 x0 (i2 x0 (i2 (i2 x1 x1) x1))) = x1 := fun x0 x1 => (((e14 (i2 (i2 x1 x1) x1) x0).symm : (i1 x0 (i2 x0 (i2 (i2 x1 x1) x1))) = (op (i2 (i2 x1 x1) x1) (i2 (i2 x1 x1) x1))).trans ((e15891 x1) : (op (i2 (i2 x1 x1) x1) (i2 (i2 x1 x1) x1)) = x1))
  have e16250 : ∀ (x0 x1 : M), (op (i2 x0 (i2 (i2 x1 x1) x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (i2 x0 (i2 (i2 x1 x1) x1)) h)) (e16128 x0 x1).symm) : (op (i2 x0 (i2 (i2 x1 x1) x1)) x1) = (op (i2 x0 (i2 (i2 x1 x1) x1)) (i1 x0 (i2 x0 (i2 (i2 x1 x1) x1))))).trans ((e7 (i2 x0 (i2 (i2 x1 x1) x1)) x0) : (op (i2 x0 (i2 (i2 x1 x1) x1)) (i1 x0 (i2 x0 (i2 (i2 x1 x1) x1)))) = x0))
  have e16926 : ∀ (x0 x1 : M), (d1 (d1 (op x0 (op x0 x1)) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 (op x0 (op x0 h)) x0) x0)) (e16250 x1 x0).symm) : (d1 (d1 (op x0 (op x0 x1)) x0) x0) = (d1 (d1 (op x0 (op x0 (op (i2 x1 (i2 (i2 x0 x0) x0)) x0))) x0) x0)).trans ((e15524 x0 (i2 x1 (i2 (i2 x0 x0) x0))) : (d1 (d1 (op x0 (op x0 (op (i2 x1 (i2 (i2 x0 x0) x0)) x0))) x0) x0) = x0))
  have e17047 : ∀ (x0 x1 : M), (d1 (d1 (op x0 x1) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 (op x0 h) x0) x0)) (e7 x0 x1).symm) : (d1 (d1 (op x0 x1) x0) x0) = (d1 (d1 (op x0 (op x0 (i1 x1 x0))) x0) x0)).trans ((e16926 x0 (i1 x1 x0)) : (d1 (d1 (op x0 (op x0 (i1 x1 x0))) x0) x0) = x0))
  have e17092 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 h x1) x1)) (e7 x1 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (d1 (op x1 (i1 x0 x1)) x1) x1)).trans ((e17047 x1 (i1 x0 x1)) : (d1 (d1 (op x1 (i1 x0 x1)) x1) x1) = x1))
  have e17138 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e27 x0 x1).symm) : (d1 x0 x1) = (d1 (d1 (i2 x0 x1) x1) x1)).trans ((e17092 (i2 x0 x1) x1) : (d1 (d1 (i2 x0 x1) x1) x1) = x1))
  have e17173 : ∀ (x0 x1 : M), (i2 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x0)) (e17138 x1 x0).symm) : (i2 x0 x0) = (i2 (d1 x1 x0) x0)).trans ((e26 x1 x0) : (i2 (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e17173 ua ua).symm.trans (e17173 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x1))) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

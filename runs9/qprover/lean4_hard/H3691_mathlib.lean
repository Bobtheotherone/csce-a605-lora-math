import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op x1 (op x1 x0))) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 (op c910 c900)) (op c910 (op c910 c900))) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c910 c900)) (op c910 h)) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c910 c900)) (op c910 (op c910 c900))) c910) (op c910 c910)) = (op (op (op (op c910 (op c910 c900)) (op c910 (op c910 c901))) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 (op c910 c900)) (op c910 (op c910 c901))) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 (op x0 x2))) x0) (op x0 x0))) (s4_6 x0 x1).symm) : (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op x0 x0)) = (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x0 (op x0 x2))) x0) (op x0 x0))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x1 x2))) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 (op x1 x2))) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 (op x1 x2))) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x1 x2))) x1) (op x1 x1))).trans ((s4_10 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x1 x2))) x1) (op x1 x1)) = x2))
    have s4_22 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) x1) (op x1 x1))) (s4_6 x1 x2).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op x0 (op x1 (op x1 (i1 x2 x1)))) x1) (op x1 x1))).trans ((s4_17 x0 x1 (i1 x2 x1)) : (op (op (op x0 (op x1 (op x1 (i1 x2 x1)))) x1) (op x1 x1)) = (i1 x2 x1)))
    have s4_29 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (op x1 x1)) = (i1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_22 x0 x1 x0).symm) : (op (op (i1 x0 x1) x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_22 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = (i1 x1 x1)))
    have s4_31 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (i1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_7 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (i1 (op x1 x0) x1) x1) (op x1 x1))).trans ((s4_29 (op x1 x0) x1) : (op (op (i1 (op x1 x0) x1) x1) (op x1 x1)) = (i1 x1 x1)))
    have s4_43 : ∀ (x0 x1 : M), (i1 x0 x0) = x1 := fun x0 x1 => (((s4_31 (op x0 (op x0 (op x0 x1))) x0).symm : (i1 x0 x0) = (op (op (op x0 (op x0 (op x0 x1))) x0) (op x0 x0))).trans ((s4_17 x0 x0 x1) : (op (op (op x0 (op x0 (op x0 x1))) x0) (op x0 x0)) = x1))
    exact (((s4_43 c900 c900).symm : c900 = (i1 c900 c900)).trans ((s4_43 c900 c901) : (i1 c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op (i2 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x0 x1)) x1) x0 (e4 x1 (op x0 (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x2))) x0) (op x0 x0)) = x2)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x0 x1)) x1) = x0)
  have e21 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) (op x0 (op x0 (op x3 (op x0 x0))))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) (op x0 (op x0 h))) x0), (e6 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) (op x0 (op x0 (op x3 (op x0 x0))))) x0) x3 (e6 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) (op x1 (op x1 x0))) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) (op x1 (op x1 x0))) x1), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e22 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x1 x0)) (op x1 (op x1 x0))) x1) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) (op x1 (op x1 x0))) x1) (op x1 x1)) = x0))
  have e25 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e22 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x1 (op x0 (op x1 x1)))) (op x1 (op x1 (op x0 (op x1 x1))))) x1)).trans ((e21 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x1 (op x0 (op x1 x1)))) (op x1 (op x1 (op x0 (op x1 x1))))) x1) = x0))
  have e26 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2 := fun x0 x1 x2 => ((e21 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2)
  have e27 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (op x0 (op x0 (op (op x3 x0) (op x0 x0))))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (op x0 (op x0 h))), (e6 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (op x0 (op x0 (op (op x3 x0) (op x0 x0))))) x3 (e6 x0 x1 (op (op x3 x0) (op x0 x0)))
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) = (d2 x1 x0) := fun x0 x1 => ((e28 x1 x0).symm : (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) = (d2 x1 x0))
  have e30 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e28 x0 x1)) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (op (op (op (op x1 (op x1 x0)) (op x1 (op x1 x0))) x1) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) (op x1 (op x1 x0))) x1) (op x1 x1)) = x0))
  have e31 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((e28 (op (op x0 x1) (op x1 x1)) x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = (op (op x1 (op x1 (op (op x0 x1) (op x1 x1)))) (op x1 (op x1 (op (op x0 x1) (op x1 x1)))))).trans ((e27 x1 (op (op x0 x1) (op x1 x1)) x0) : (op (op x1 (op x1 (op (op x0 x1) (op x1 x1)))) (op x1 (op x1 (op (op x0 x1) (op x1 x1))))) = x0))
  have e47 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e24 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e55 : ∀ (x1 x2 : M), (op (d2 (op x2 (op x1 x1)) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e30 h x1)⟩) (op (d2 (op x2 (op x1 x1)) x1) x1) x2 (e30 (op x2 (op x1 x1)) x1)
  have e56 : ∀ (x0 x1 : M), (op (d2 (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => ((e55 x1 x0) : (op (d2 (op x0 (op x1 x1)) x1) x1) = x0)
  have e64 : ∀ (x1 x2 : M), (op (op (d2 x2 x1) x1) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 x1)), (e31 h x1)⟩) (op (op (d2 x2 x1) x1) (op x1 x1)) x2 (e31 (d2 x2 x1) x1)
  obtain ⟨d3, e65⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e66 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e65 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e67 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e65 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x1)) x1)).trans ((e31 x0 x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = x0))
  have e68 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e65 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op (d2 x0 x1) x1) (op x1 x1))).trans ((e64 x1 x0) : (op (op (d2 x0 x1) x1) (op x1 x1)) = x0))
  have e86 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e66 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e25 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e90 : ∀ (x0 x1 : M), (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (op x0 (op x1 x1)) x1))) (e56 x0 x1).symm) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1))).trans ((e8 (d2 (op x0 (op x1 x1)) x1) x1) : (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e101 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (i2 x0 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e9 x0 x1).symm) : (op x0 x0) = (op x0 (op (i2 x0 x1) (op (i2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (op h (op (i2 x0 x1) (op (i2 x0 x1) x1)))) (e9 x0 x1).symm) : (op x0 (op (i2 x0 x1) (op (i2 x0 x1) x1))) = (op (op (i2 x0 x1) (op (i2 x0 x1) x1)) (op (i2 x0 x1) (op (i2 x0 x1) x1))))).trans ((e29 (i2 x0 x1) x1) : (op (op (i2 x0 x1) (op (i2 x0 x1) x1)) (op (i2 x0 x1) (op (i2 x0 x1) x1))) = (d2 x1 (i2 x0 x1))))
  have e117 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e47 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e25 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e131 : ∀ (x0 x1 : M), (i1 (d2 x0 (i2 x1 x0)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e101 x1 x0).symm) : (i1 (d2 x0 (i2 x1 x0)) x1) = (i1 (op x1 x1) x1)).trans ((e8 x1 x1) : (i1 (op x1 x1) x1) = x1))
  have e139 : ∀ (x0 x1 : M), (d3 (op x0 x0) (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (i2 x0 x1))) (e101 x0 x1)) : (d3 (op x0 x0) (i2 x0 x1)) = (d3 (d2 x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e68 x1 (i2 x0 x1)) : (d3 (d2 x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e154 : ∀ (x0 x2 : M), (i2 x0 (d3 (op x0 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 (op x0 x0) h)) (fun (h : M) => ⟨(i2 x0 h), (e139 x0 h)⟩) (i2 x0 (d3 (op x0 x0) x2)) x2 (e139 x0 (d3 (op x0 x0) x2))
  have e155 : ∀ (x0 x1 : M), (i2 x0 (d3 (op x0 x0) x1)) = x1 := fun x0 x1 => ((e154 x0 x1) : (i2 x0 (d3 (op x0 x0) x1)) = x1)
  have e165 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 (op x1 x1) x0))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op h (d3 (op x1 x1) x0)))) (e155 x1 x0).symm) : (op x0 (op x0 (d3 (op x1 x1) x0))) = (op x0 (op (i2 x1 (d3 (op x1 x1) x0)) (d3 (op x1 x1) x0)))).trans ((congrArg (fun (h : M) => (op h (op (i2 x1 (d3 (op x1 x1) x0)) (d3 (op x1 x1) x0)))) (e155 x1 x0).symm) : (op x0 (op (i2 x1 (d3 (op x1 x1) x0)) (d3 (op x1 x1) x0))) = (op (i2 x1 (d3 (op x1 x1) x0)) (op (i2 x1 (d3 (op x1 x1) x0)) (d3 (op x1 x1) x0))))).trans ((e9 x1 (d3 (op x1 x1) x0)) : (op (i2 x1 (d3 (op x1 x1) x0)) (op (i2 x1 (d3 (op x1 x1) x0)) (d3 (op x1 x1) x0))) = x1))
  have e202 : ∀ (x0 x2 : M), (d2 (op x0 (op (i1 x0 x2) (i1 x0 x2))) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (op x0 (op h h)) h), (e90 x0 h)⟩) (d2 (op x0 (op (i1 x0 x2) (i1 x0 x2))) (i1 x0 x2)) x2 (e90 x0 (i1 x0 x2))
  obtain ⟨d4, e203⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (d2 (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e206 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e203 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (d2 (op x0 (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1))).trans ((e202 x0 x1) : (d2 (op x0 (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1)) = x1))
  have e219 : ∀ (x0 x1 : M), (d4 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x1 x0))) (e8 x1 x0).symm) : (d4 x0 (op x1 x0)) = (d4 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e206 (op x1 x0) x1) : (d4 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e225 : ∀ (x0 x1 : M), (d4 x0 (d2 x1 (i2 x0 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d2 x1 (i2 x0 x1)))) (e131 x1 x0).symm) : (d4 x0 (d2 x1 (i2 x0 x1))) = (d4 (i1 (d2 x1 (i2 x0 x1)) x0) (d2 x1 (i2 x0 x1)))).trans ((e206 (d2 x1 (i2 x0 x1)) x0) : (d4 (i1 (d2 x1 (i2 x0 x1)) x0) (d2 x1 (i2 x0 x1))) = x0))
  have e270 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e117 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e117 (d1 x3 x2) x1 x2)
  obtain ⟨d5, e271⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e273 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e271 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e117 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e274 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e271 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e270 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e281 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e273 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d5 x0 x1) x1) (op x1 x1))).trans ((e24 (d5 x0 x1) x1) : (op (d1 (d5 x0 x1) x1) (op x1 x1)) = (d5 x0 x1)))
  have e294 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e86 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d1 (d3 x0 x1) x1) x1)).trans ((e274 (d3 x0 x1) x1) : (d5 (d1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e567 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x0 x2) (op x0 x2)) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (d3 (op h h) x0)), (e165 x0 h)⟩) (op x0 (d3 (op (op x0 x2) (op x0 x2)) x0)) x2 (e165 x0 (op x0 x2))
  obtain ⟨d6, e568⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op x1 (d3 (op x0 x0) x1)) := ⟨fun x0 x1 => (op x1 (d3 (op x0 x0) x1)), fun x0 x1 => rfl⟩
  have e570 : ∀ (x0 x1 : M), (op x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e568 x1 x0)) : (op x0 (d6 x1 x0)) = (op x0 (op x0 (d3 (op x1 x1) x0)))).trans ((e165 x0 x1) : (op x0 (op x0 (d3 (op x1 x1) x0))) = x1))
  have e571 : ∀ (x0 x1 : M), (d6 (op x0 x1) x0) = x1 := fun x0 x1 => (((e568 (op x0 x1) x0) : (d6 (op x0 x1) x0) = (op x0 (d3 (op (op x0 x1) (op x0 x1)) x0))).trans ((e567 x0 x1) : (op x0 (d3 (op (op x0 x1) (op x0 x1)) x0)) = x1))
  have e586 : ∀ (x0 x1 : M), (i2 (op x0 x1) (d6 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) (d6 x1 x0))) (e570 x0 x1).symm) : (i2 (op x0 x1) (d6 x1 x0)) = (i2 (op x0 (op x0 (d6 x1 x0))) (d6 x1 x0))).trans ((e10 x0 (d6 x1 x0)) : (i2 (op x0 (op x0 (d6 x1 x0))) (d6 x1 x0)) = x0))
  have e656 : ∀ (x0 x1 : M), (d4 (op x0 x1) (d2 (d6 x1 x0) x0)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (op x0 x1) (d2 (d6 x1 x0) h))) (e586 x0 x1).symm) : (d4 (op x0 x1) (d2 (d6 x1 x0) x0)) = (d4 (op x0 x1) (d2 (d6 x1 x0) (i2 (op x0 x1) (d6 x1 x0))))).trans ((e225 (op x0 x1) (d6 x1 x0)) : (d4 (op x0 x1) (d2 (d6 x1 x0) (i2 (op x0 x1) (d6 x1 x0)))) = (op x0 x1)))
  have e16435 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 (op x0 (d5 x2 x0)))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) (op x0 (op x0 h))) x0)) (e281 x2 x0).symm) : (op (op (op x0 (op x0 x1)) (op x0 (op x0 (d5 x2 x0)))) x0) = (op (op (op x0 (op x0 x1)) (op x0 (op x0 (op x2 (op x0 x0))))) x0)).trans ((e26 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op x0 (op x0 (op x2 (op x0 x0))))) x0) = x2))
  have e16438 : ∀ (x0 x1 x3 : M), (op x0 (op x0 (d5 (op (op (op x0 (op x0 x1)) x3) x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (fun (h : M) => ⟨(op x0 (op x0 (d5 h x0))), (e16435 x0 x1 h)⟩) (op x0 (op x0 (d5 (op (op (op x0 (op x0 x1)) x3) x0) x0))) x3 (e16435 x0 x1 (op (op (op x0 (op x0 x1)) x3) x0))
  have e16439 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e294 (op (op x0 (op x0 x1)) x2) x0).symm) : (op x0 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0))) = (op x0 (op x0 (d5 (op (op (op x0 (op x0 x1)) x2) x0) x0)))).trans ((e16438 x0 x1 x2) : (op x0 (op x0 (d5 (op (op (op x0 (op x0 x1)) x2) x0) x0))) = x2))
  have e16732 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((((((e219 x2 (op x0 (op x0 x1))).symm : (op x0 (op x0 x1)) = (d4 x2 (op (op x0 (op x0 x1)) x2))).trans ((congrArg (fun (h : M) => (d4 x2 h)) (e67 (op (op x0 (op x0 x1)) x2) x0).symm) : (d4 x2 (op (op x0 (op x0 x1)) x2)) = (d4 x2 (d2 (d3 (op (op x0 (op x0 x1)) x2) x0) x0)))).trans ((congrArg (fun (h : M) => (d4 x2 (d2 h x0))) (e571 x0 (d3 (op (op x0 (op x0 x1)) x2) x0)).symm) : (d4 x2 (d2 (d3 (op (op x0 (op x0 x1)) x2) x0) x0)) = (d4 x2 (d2 (d6 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0)) x0) x0)))).trans ((congrArg (fun (h : M) => (d4 h (d2 (d6 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0)) x0) x0))) (e16439 x0 x1 x2).symm) : (d4 x2 (d2 (d6 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0)) x0) x0)) = (d4 (op x0 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0))) (d2 (d6 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0)) x0) x0)))).trans ((e656 x0 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0))) : (d4 (op x0 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0))) (d2 (d6 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0)) x0) x0)) = (op x0 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0))))).trans ((e16439 x0 x1 x2) : (op x0 (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0))) = x2))
  intro ua ub
  exact (e16732 ua ua ua).symm.trans (e16732 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

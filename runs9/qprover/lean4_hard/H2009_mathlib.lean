import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x0)) x1) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x0)) x1) (op x1 (op x1 x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op x0 x2))) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 (op x0 x2))) x0)) (s2_3 x2 x0 x1).symm) : (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x0) = (op (op (op (op x0 (op (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2)) x0) (op x0 (op x0 x2))) x0)).trans ((s2_3 x0 (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2) : (op (op (op (op x0 (op (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2)) x0) (op x0 (op x0 x2))) x0) = x2))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) c910) (op c910 (op c910 c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) c910) (op c910 h)) c910)) s2_4) : (op (op (op (op c910 c900) c910) (op c910 (op c910 c900))) c910) = (op (op (op (op c910 c900) c910) (op c910 (op c910 c901))) c910))).trans ((s2_7 c910 c900 c901) : (op (op (op (op c910 c900) c910) (op c910 (op c910 c901))) c910) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op x0 x2))) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 (op x0 x2))) x0)) (s4_5 x2 x0 x1).symm) : (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x0) = (op (op (op (op x0 (op (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2)) x0) (op x0 (op x0 x2))) x0)).trans ((s4_5 x0 (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2) : (op (op (op (op x0 (op (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2)) x0) (op x0 (op x0 x2))) x0) = x2))
    have s4_18 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 (op x1 x2))) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 (op x1 x2))) x1)) (s4_6 x1 x0).symm) : (op (op (op x0 x1) (op x1 (op x1 x2))) x1) = (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 (op x1 x2))) x1)).trans ((s4_17 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 (op x1 x2))) x1) = x2))
    have s4_30 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x1 x2))) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 (op x1 x2))) x1)) (s4_18 x0 x1 x0).symm) : (op (op x0 (op x1 (op x1 x2))) x1) = (op (op (op (op (op x0 x1) (op x1 (op x1 x0))) x1) (op x1 (op x1 x2))) x1)).trans ((s4_18 (op (op x0 x1) (op x1 (op x1 x0))) x1 x2) : (op (op (op (op (op x0 x1) (op x1 (op x1 x0))) x1) (op x1 (op x1 x2))) x1) = x2))
    have s4_36 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s4_30 x0 (op x1 (op x1 x2)) x0).symm) : (op x0 x1) = (op (op (op x0 (op (op x1 (op x1 x2)) (op (op x1 (op x1 x2)) x0))) (op x1 (op x1 x2))) x1)).trans ((s4_30 (op x0 (op (op x1 (op x1 x2)) (op (op x1 (op x1 x2)) x0))) x1 x2) : (op (op (op x0 (op (op x1 (op x1 x2)) (op (op x1 (op x1 x2)) x0))) (op x1 (op x1 x2))) x1) = x2))
    exact (((s4_36 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_36 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op (i2 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x0 x1)) x1) x0 (e4 x1 (op x0 (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x2)) x0) (op x0 (op x0 x2))) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x0 x1)) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) (i1 x1 x0))) (e7 x0 x1).symm) : (i2 (op x0 x1) (i1 x1 x0)) = (i2 (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0))).trans ((e10 x0 (i1 x1 x0)) : (i2 (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0)) = x0))
  have e15 : ∀ (x0 x1 : M), (i2 x0 (i1 (i1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 (i1 x0 x1) x1))) (e7 x1 x0).symm) : (i2 x0 (i1 (i1 x0 x1) x1)) = (i2 (op x1 (i1 x0 x1)) (i1 (i1 x0 x1) x1))).trans ((e14 x1 (i1 x0 x1)) : (i2 (op x1 (i1 x0 x1)) (i1 (i1 x0 x1) x1)) = x1))
  have e16 : ∀ (x0 x2 : M), (i1 (i1 x0 (i2 x0 x2)) (i2 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(i1 (i1 x0 h) h), (e15 x0 h)⟩) (i1 (i1 x0 (i2 x0 x2)) (i2 x0 x2)) x2 (e15 x0 (i2 x0 x2))
  have e17 : ∀ (x0 x1 : M), (i1 (i1 x0 (i2 x0 x1)) (i2 x0 x1)) = x1 := fun x0 x1 => ((e16 x0 x1) : (i1 (i1 x0 (i2 x0 x1)) (i2 x0 x1)) = x1)
  have e21 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x1 (op x3 x0))) x0) (op x0 (op x0 (op x3 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x1 h)) x0) (op x0 (op x0 h))), (e6 x0 x1 h)⟩) (op (op (op x0 (op x1 (op x3 x0))) x0) (op x0 (op x0 (op x3 x0)))) x3 (e6 x0 x1 (op x3 x0))
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 x0)) x1) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x0)) x1) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e22 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x0 x0)) x1) (op x1 (op x1 x0))) x1)).trans ((e6 x1 x0 x0) : (op (op (op (op x1 (op x0 x0)) x1) (op x1 (op x1 x0))) x1) = x0))
  have e25 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e22 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op (op x0 x1) (op x0 x1))) x1) (op x1 (op x1 (op x0 x1))))).trans ((e21 x1 (op x0 x1) x0) : (op (op (op x1 (op (op x0 x1) (op x0 x1))) x1) (op x1 (op x1 (op x0 x1)))) = x0))
  have e32 : ∀ (x0 x1 : M), (op (op (op x0 (i2 x0 x1)) x0) (i2 x0 x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op x0 (i2 x0 x1)) h) (i2 x0 x1))) (e9 x0 x1).symm) : (op (op (op x0 (i2 x0 x1)) x0) (i2 x0 x1)) = (op (op (op x0 (i2 x0 x1)) (op (i2 x0 x1) (op (i2 x0 x1) x1))) (i2 x0 x1))).trans ((congrArg (fun (h : M) => (op (op (op h (i2 x0 x1)) (op (i2 x0 x1) (op (i2 x0 x1) x1))) (i2 x0 x1))) (e9 x0 x1).symm) : (op (op (op x0 (i2 x0 x1)) (op (i2 x0 x1) (op (i2 x0 x1) x1))) (i2 x0 x1)) = (op (op (op (op (i2 x0 x1) (op (i2 x0 x1) x1)) (i2 x0 x1)) (op (i2 x0 x1) (op (i2 x0 x1) x1))) (i2 x0 x1)))).trans ((e6 (i2 x0 x1) (i2 x0 x1) x1) : (op (op (op (op (i2 x0 x1) (op (i2 x0 x1) x1)) (i2 x0 x1)) (op (i2 x0 x1) (op (i2 x0 x1) x1))) (i2 x0 x1)) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 (op x0 x2))) x0)) (e6 x2 x0 x1).symm) : (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x0) = (op (op (op (op x0 (op (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2)) x0) (op x0 (op x0 x2))) x0)).trans ((e6 x0 (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2) : (op (op (op (op x0 (op (op (op (op x2 (op x0 x1)) x2) (op x2 (op x2 x1))) x2)) x0) (op x0 (op x0 x2))) x0) = x2))
  have e68 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (i1 (i1 x0 x1) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e15 x0 x1).symm) : (op (op (op x0 x1) x0) x1) = (op (op (op x0 x1) x0) (i2 x0 (i1 (i1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) (i2 x0 (i1 (i1 x0 x1) x1)))) (e15 x0 x1).symm) : (op (op (op x0 x1) x0) (i2 x0 (i1 (i1 x0 x1) x1))) = (op (op (op x0 (i2 x0 (i1 (i1 x0 x1) x1))) x0) (i2 x0 (i1 (i1 x0 x1) x1))))).trans ((e32 x0 (i1 (i1 x0 x1) x1)) : (op (op (op x0 (i2 x0 (i1 (i1 x0 x1) x1))) x0) (i2 x0 (i1 (i1 x0 x1) x1))) = (i1 (i1 x0 x1) x1)))
  have e72 : ∀ (x0 x1 : M), (d1 x0 (i2 x1 x0)) = (op (op x1 (i2 x1 x0)) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i2 x1 x0))) (e32 x1 x0).symm) : (d1 x0 (i2 x1 x0)) = (d1 (op (op (op x1 (i2 x1 x0)) x1) (i2 x1 x0)) (i2 x1 x0))).trans ((e25 (op (op x1 (i2 x1 x0)) x1) (i2 x1 x0)) : (d1 (op (op (op x1 (i2 x1 x0)) x1) (i2 x1 x0)) (i2 x1 x0)) = (op (op x1 (i2 x1 x0)) x1)))
  have e106 : ∀ (x0 x1 : M), (d1 (d1 x0 (i2 x1 x0)) x1) = (op x1 (i2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e72 x0 x1)) : (d1 (d1 x0 (i2 x1 x0)) x1) = (d1 (op (op x1 (i2 x1 x0)) x1) x1)).trans ((e25 (op x1 (i2 x1 x0)) x1) : (d1 (op (op x1 (i2 x1 x0)) x1) x1) = (op x1 (i2 x1 x0))))
  have e223 : ∀ (x0 x1 x3 : M), (op x0 (op x0 (op (op (op (op x0 x1) x0) x3) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) x0) h) x0)) (fun (h : M) => ⟨(op x0 (op x0 h)), (e38 x0 x1 h)⟩) (op x0 (op x0 (op (op (op (op x0 x1) x0) x3) x0))) x3 (e38 x0 x1 (op (op (op (op x0 x1) x0) x3) x0))
  have e224 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x0 x1) x0) x2) x0))) = x2 := fun x0 x1 x2 => ((e223 x0 x1 x2) : (op x0 (op x0 (op (op (op (op x0 x1) x0) x2) x0))) = x2)
  obtain ⟨d2, e260⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x1) x0) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) x0) x1), fun x0 x1 => rfl⟩
  have e261 : ∀ (x0 x1 : M), (op (i1 (i1 x0 x1) x1) x0) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e68 x0 x1).symm) : (op (i1 (i1 x0 x1) x1) x0) = (op (op (op (op x0 x1) x0) x1) x0)).trans ((e260 x1 x0).symm : (op (op (op (op x0 x1) x0) x1) x0) = (d2 x1 x0)))
  have e262 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e260 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op (op (op (op x0 x1) x0) x1) x0)))).trans ((e224 x0 x1 x1) : (op x0 (op x0 (op (op (op (op x0 x1) x0) x1) x0))) = x1))
  have e297 : ∀ (x0 x1 : M), (i2 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d2 x0 x1))) (e262 x1 x0).symm) : (i2 x0 (d2 x0 x1)) = (i2 (op x1 (op x1 (d2 x0 x1))) (d2 x0 x1))).trans ((e10 x1 (d2 x0 x1)) : (i2 (op x1 (op x1 (d2 x0 x1))) (d2 x0 x1)) = x1))
  have e327 : ∀ (x0 x1 : M), (d2 (i2 x0 x1) x0) = (op x1 x0) := fun x0 x1 => (((e261 x0 (i2 x0 x1)).symm : (d2 (i2 x0 x1) x0) = (op (i1 (i1 x0 (i2 x0 x1)) (i2 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e17 x0 x1)) : (op (i1 (i1 x0 (i2 x0 x1)) (i2 x0 x1)) x0) = (op x1 x0)))
  have e401 : ∀ (x0 x1 : M), (i2 (i2 x0 x1) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (i2 x0 x1) h)) (e327 x0 x1).symm) : (i2 (i2 x0 x1) (op x1 x0)) = (i2 (i2 x0 x1) (d2 (i2 x0 x1) x0))).trans ((e297 (i2 x0 x1) x0) : (i2 (i2 x0 x1) (d2 (i2 x0 x1) x0)) = x0))
  have e437 : ∀ (x0 x1 : M), (i2 (i2 x0 (d1 x1 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (i2 x0 (d1 x1 x0)) h)) (e24 x1 x0).symm) : (i2 (i2 x0 (d1 x1 x0)) x1) = (i2 (i2 x0 (d1 x1 x0)) (op (d1 x1 x0) x0))).trans ((e401 x0 (d1 x1 x0)) : (i2 (i2 x0 (d1 x1 x0)) (op (d1 x1 x0) x0)) = x0))
  have e520 : ∀ (x1 x2 : M), (i2 (i2 x2 x1) (d1 x1 (i2 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(i2 h (d1 x1 h)), (e437 h x1)⟩) (i2 (i2 x2 x1) (d1 x1 (i2 x2 x1))) x2 (e437 (i2 x2 x1) x1)
  have e521 : ∀ (x0 x1 : M), (i2 (i2 x0 x1) (d1 x1 (i2 x0 x1))) = x0 := fun x0 x1 => ((e520 x1 x0) : (i2 (i2 x0 x1) (d1 x1 (i2 x0 x1))) = x0)
  have e550 : ∀ (x0 x1 : M), (op (i2 x0 x1) x0) = x0 := fun x0 x1 => ((((((congrArg (fun (h : M) => (op (i2 x0 x1) h)) (e521 x0 x1).symm) : (op (i2 x0 x1) x0) = (op (i2 x0 x1) (i2 (i2 x0 x1) (d1 x1 (i2 x0 x1))))).trans ((e106 (d1 x1 (i2 x0 x1)) (i2 x0 x1)).symm : (op (i2 x0 x1) (i2 (i2 x0 x1) (d1 x1 (i2 x0 x1)))) = (d1 (d1 (d1 x1 (i2 x0 x1)) (i2 (i2 x0 x1) (d1 x1 (i2 x0 x1)))) (i2 x0 x1)))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 x1 (i2 x0 x1)) h) (i2 x0 x1))) (e521 x0 x1)) : (d1 (d1 (d1 x1 (i2 x0 x1)) (i2 (i2 x0 x1) (d1 x1 (i2 x0 x1)))) (i2 x0 x1)) = (d1 (d1 (d1 x1 (i2 x0 x1)) x0) (i2 x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h (i2 x0 x1))) (e106 x1 x0)) : (d1 (d1 (d1 x1 (i2 x0 x1)) x0) (i2 x0 x1)) = (d1 (op x0 (i2 x0 x1)) (i2 x0 x1)))).trans ((e25 x0 (i2 x0 x1)) : (d1 (op x0 (i2 x0 x1)) (i2 x0 x1)) = x0))
  have e562 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e297 x1 x0).symm) : (op x0 x1) = (op (i2 x1 (d2 x1 x0)) x1)).trans ((e550 x1 (d2 x1 x0)) : (op (i2 x1 (d2 x1 x0)) x1) = x1))
  have e569 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e562 (d1 x1 x0) x0).symm : x0 = (op (d1 x1 x0) x0)).trans ((e24 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e569 ua ua).symm.trans (e569 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x0)) x1) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

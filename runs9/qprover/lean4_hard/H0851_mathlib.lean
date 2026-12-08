import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x1 x3))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x1 x3))) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x0 x2))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x0 x2))) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 (op c910 c900))) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 (op c910 c900))) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c900 (op c910 c900))) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 (op c900 (op c910 c900))) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op c900 (op c910 c900))) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x0 x2))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x0 x2))) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) x0) (op x0 x0))) (s4_5 x0 x0 x0 x1).symm) : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (op (op (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) x0) (op x0 x0))) (op x0 x2)) x0) (op x0 x0))).trans ((s4_5 x0 (op (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) x0) x0 x2) : (op (op (op (op x0 (op (op (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) x0) (op x0 x0))) (op x0 x2)) x0) (op x0 x0)) = x2))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s4_15 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_24 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_16 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_16 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_30 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_24 (op x0 (op x0 x1)) x0).symm : x0 = (op (op (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((s4_16 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_30 c900 c900).symm : c900 = c900).trans ((s4_30 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i2 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op x0 (op x1 x2)) x1 x2) x0 (e4 x1 x2 (op x0 (op x1 x2)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x0 x2))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x0 x2))) (op x0 x3)) x0) (op x0 x0)) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (i2 x0 x1 x2) (op x1 x2)) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op x0 (op x1 x2)) x1 x2) = x0)
  have e14 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 (i1 x2 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 x1 (i1 x2 x1)) h)) (e7 x1 x2).symm) : (op (i2 x0 x1 (i1 x2 x1)) x2) = (op (i2 x0 x1 (i1 x2 x1)) (op x1 (i1 x2 x1)))).trans ((e9 x0 x1 (i1 x2 x1)) : (op (i2 x0 x1 (i1 x2 x1)) (op x1 (i1 x2 x1))) = x0))
  obtain ⟨d1, e21⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i2 x0 x0 (i1 x1 x0)) := ⟨fun x0 x1 => (i2 x0 x0 (i1 x1 x0)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e21 x0 x1)) : (op (d1 x0 x1) x1) = (op (i2 x0 x0 (i1 x1 x0)) x1)).trans ((e14 x0 x0 x1) : (op (i2 x0 x0 (i1 x1 x0)) x1) = x0))
  have e67 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 (op x0 x2))) (op x0 (op x4 (op x0 x0)))) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x1 (op x0 x2))) (op x0 h)) x0), (e6 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 (op x0 x2))) (op x0 (op x4 (op x0 x0)))) x0) x4 (e6 x0 x1 x2 (op x4 (op x0 x0)))
  obtain ⟨d2, e68⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 (op x0 (op x1 x0))) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x0 (op x1 x0))) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e68 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x0 (op x1 x0))) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x1 x0))) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e71 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e68 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op (op x0 (op x1 x1)) (op x1 (op x0 (op x1 x1))))) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e67 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op (op x0 (op x1 x1)) (op x1 (op x0 (op x1 x1))))) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e72 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x0 x2))) (op x0 (op x3 (op x0 x0)))) x0) = x3 := fun x0 x1 x2 x3 => ((e67 x0 x1 x2 x3) : (op (op (op x0 (op x1 (op x0 x2))) (op x0 (op x3 (op x0 x0)))) x0) = x3)
  have e95 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d2 x1 x0)) := fun x0 x1 => (((e8 (d2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d2 x1 x0))) (e70 x1 x0)) : (i1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0)) = (i1 x1 (d2 x1 x0))))
  have e97 : ∀ (x0 x1 : M), (i2 x0 x1 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1 x1)) (e70 x0 x1).symm) : (i2 x0 x1 x1) = (i2 (op (d2 x0 x1) (op x1 x1)) x1 x1)).trans ((e10 (d2 x0 x1) x1 x1) : (i2 (op (d2 x0 x1) (op x1 x1)) x1 x1) = (d2 x0 x1)))
  obtain ⟨d4, e118⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e119 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e118 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d4 x0 x1))
  have e137 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d4 (d1 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e23 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (d1 x0 x1) x1) (op x1 x1))).trans ((e119 (d1 x0 x1) x1) : (op (op (d1 x0 x1) x1) (op x1 x1)) = (d4 (d1 x0 x1) x1)))
  have e142 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e119 x0 x1).symm) : (d2 (d4 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x1)) x1)).trans ((e71 (op x0 x1) x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e173 : ∀ (x0 x1 x2 : M), (d2 (op x0 (i1 x1 (d2 x1 x2))) x2) = x0 := fun x0 x1 x2 => ((((e97 (op x0 (i1 x1 (d2 x1 x2))) x2).symm : (d2 (op x0 (i1 x1 (d2 x1 x2))) x2) = (i2 (op x0 (i1 x1 (d2 x1 x2))) x2 x2)).trans ((congrArg (fun (h : M) => (i2 (op x0 h) x2 x2)) (e95 x2 x1).symm) : (i2 (op x0 (i1 x1 (d2 x1 x2))) x2 x2) = (i2 (op x0 (op x2 x2)) x2 x2))).trans ((e10 x0 x2 x2) : (i2 (op x0 (op x2 x2)) x2 x2) = x0))
  have e241 : ∀ (x1 x2 x3 : M), (op (d2 x3 x2) (i1 x1 (d2 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d2 x1 x2))), (e173 h x1 x2)⟩) (op (d2 x3 x2) (i1 x1 (d2 x1 x2))) x3 (e173 (d2 x3 x2) x1 x2)
  obtain ⟨d5, e242⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d2 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e243 : ∀ (x0 x1 : M), (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1) := fun x0 x1 => ((e242 x0 x1).symm : (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1))
  have e245 : ∀ (x0 x1 : M), (d5 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e242 (d2 x0 x1) x1) : (d5 (d2 x0 x1) x1) = (op (d2 x0 x1) (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1)))).trans ((e241 (d2 x0 x1) x1 x0) : (op (d2 x0 x1) (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1))) = x0))
  have e261 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e142 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d2 (d4 x0 x1) x1) x1)).trans ((e245 (d4 x0 x1) x1) : (d5 (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e269 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = (d5 x0 x1) := fun x0 x1 => ((((e137 x0 x1).symm : (d4 (d1 x0 x1) x1) = (op x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e95 x1 x0)) : (op x0 (op x1 x1)) = (op x0 (i1 x0 (d2 x0 x1))))).trans ((e243 x0 x1) : (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1)))
  have e3250 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x0 x2))) (op x0 (d5 x3 x0))) x0) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op x0 x2))) (op x0 h)) x0)) (e269 x3 x0).symm) : (op (op (op x0 (op x1 (op x0 x2))) (op x0 (d5 x3 x0))) x0) = (op (op (op x0 (op x1 (op x0 x2))) (op x0 (d4 (d1 x3 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op x0 x2))) (op x0 h)) x0)) (e137 x3 x0).symm) : (op (op (op x0 (op x1 (op x0 x2))) (op x0 (d4 (d1 x3 x0) x0))) x0) = (op (op (op x0 (op x1 (op x0 x2))) (op x0 (op x3 (op x0 x0)))) x0))).trans ((e72 x0 x1 x2 x3) : (op (op (op x0 (op x1 (op x0 x2))) (op x0 (op x3 (op x0 x0)))) x0) = x3))
  have e3251 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x1 (op x0 x2))) (op x0 (d5 (op x4 x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 (op x0 x2))) (op x0 (d5 h x0))), (e3250 x0 x1 x2 h)⟩) (op (op x0 (op x1 (op x0 x2))) (op x0 (d5 (op x4 x0) x0))) x4 (e3250 x0 x1 x2 (op x4 x0))
  have e3252 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op x0 x2))) (op x0 (d4 x3 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 (op x0 x2))) (op x0 h))) (e261 x3 x0).symm) : (op (op x0 (op x1 (op x0 x2))) (op x0 (d4 x3 x0))) = (op (op x0 (op x1 (op x0 x2))) (op x0 (d5 (op x3 x0) x0)))).trans ((e3251 x0 x1 x2 x3) : (op (op x0 (op x1 (op x0 x2))) (op x0 (d5 (op x3 x0) x0))) = x3))
  have e3307 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d4 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d4 x2 x0)))) (e9 x1 x0 x0).symm) : (op (op x0 x1) (op x0 (d4 x2 x0))) = (op (op x0 (op (i2 x1 x0 x0) (op x0 x0))) (op x0 (d4 x2 x0)))).trans ((e3252 x0 (i2 x1 x0 x0) x0 x2) : (op (op x0 (op (i2 x1 x0 x0) (op x0 x0))) (op x0 (d4 x2 x0))) = x2))
  have e3442 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d4 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (d4 x2 x1)))) (e7 x1 x0).symm) : (op x0 (op x1 (d4 x2 x1))) = (op (op x1 (i1 x0 x1)) (op x1 (d4 x2 x1)))).trans ((e3307 x1 (i1 x0 x1) x2) : (op (op x1 (i1 x0 x1)) (op x1 (d4 x2 x1))) = x2))
  have e3531 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e9 x0 x0 (d4 x1 x0)).symm : x0 = (op (i2 x0 x0 (d4 x1 x0)) (op x0 (d4 x1 x0)))).trans ((e3442 (i2 x0 x0 (d4 x1 x0)) x0 x1) : (op (i2 x0 x0 (d4 x1 x0)) (op x0 (d4 x1 x0))) = x1))
  intro ua ub
  exact (e3531 ua ua).symm.trans (e3531 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x1 x3))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

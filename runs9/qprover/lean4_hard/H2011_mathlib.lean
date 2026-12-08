import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op x0 (op x0 (op x2 x0)))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op x0 (op x0 (op x2 x0)))) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 (op c910 c900))) = (op c901 (op c901 (op c910 c901))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x1) = x2)
    have s2_4 : (op c900 (op c900 (op c910 c900))) = (op c901 (op c901 (op c910 c901))) := (hyp : (op c900 (op c900 (op c910 c900))) = (op c901 (op c901 (op c910 c901))))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op (op c900 (op c900 c910)) (op c900 (op c900 (op c910 c900)))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op c900 c910)) h) c910)) s2_4) : (op (op (op c900 (op c900 c910)) (op c900 (op c900 (op c910 c900)))) c910) = (op (op (op c900 (op c900 c910)) (op c901 (op c901 (op c910 c901)))) c910))).trans ((s2_3 c900 c910 c901) : (op (op (op c900 (op c900 c910)) (op c901 (op c901 (op c910 c901)))) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) (op x1 (i1 x2 x1)))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 (op x1 x0)))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 (op x1 x0)))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 (op x1 x0))) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 (op x1 x0))) x1) x0 (e2 x1 (op x0 (op x0 (op x1 x0))))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x1) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) (op x1 (i1 x0 x1)))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (op x1 (i1 x0 x1)))) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 (op x1 x0))) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 (op x1 x0))) x1) = x0)
    have s4_8 : (op (op c910 c900) c910) = (op (op c910 c901) c910) := (hyp : (op (op c910 c900) c910) = (op (op c910 c901) c910))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x2) x1) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x1)) (s4_6 x2 x1).symm) : (op (op (op x0 (op x0 x1)) x2) x1) = (op (op (op x0 (op x0 x1)) (op (i1 x2 x1) (op (i1 x2 x1) (op x1 (i1 x2 x1))))) x1)).trans ((s4_5 x0 x1 (i1 x2 x1)) : (op (op (op x0 (op x0 x1)) (op (i1 x2 x1) (op (i1 x2 x1) (op x1 (i1 x2 x1))))) x1) = (i1 x2 x1)))
    have s4_24 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 x1)) x2) (i1 x2 x1)) x3) x1) = (i1 x3 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 (op x0 x1)) x2) h) x3) x1)) (s4_16 x0 x1 x2).symm) : (op (op (op (op (op x0 (op x0 x1)) x2) (i1 x2 x1)) x3) x1) = (op (op (op (op (op x0 (op x0 x1)) x2) (op (op (op x0 (op x0 x1)) x2) x1)) x3) x1)).trans ((s4_16 (op (op x0 (op x0 x1)) x2) x1 x3) : (op (op (op (op (op x0 (op x0 x1)) x2) (op (op (op x0 (op x0 x1)) x2) x1)) x3) x1) = (i1 x3 x1)))
    have s4_77 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x2) x3) x1) = (i1 x3 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) h) x3) x1)) (s4_7 x2 x1).symm) : (op (op (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x2) x3) x1) = (op (op (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) (i1 (op x2 (op x2 (op x1 x2))) x1)) x3) x1)).trans ((s4_24 x0 x1 (op x2 (op x2 (op x1 x2))) x3) : (op (op (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) (i1 (op x2 (op x2 (op x1 x2))) x1)) x3) x1) = (i1 x3 x1)))
    have s4_417 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (i1 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op h x1) x0)) (s4_7 x0 x0).symm) : (op (op x0 x1) x0) = (op (op (i1 (op x0 (op x0 (op x0 x0))) x0) x1) x0)).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (s4_16 x0 x0 (op x0 (op x0 (op x0 x0)))).symm) : (op (op (i1 (op x0 (op x0 (op x0 x0))) x0) x1) x0) = (op (op (op (op (op x0 (op x0 x0)) (op x0 (op x0 (op x0 x0)))) x0) x1) x0))).trans ((s4_77 x0 x0 x0 x1) : (op (op (op (op (op x0 (op x0 x0)) (op x0 (op x0 (op x0 x0)))) x0) x1) x0) = (i1 x1 x0)))
    have s4_533 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_417 c910 c900).symm : (i1 c900 c910) = (op (op c910 c900) c910)).trans (s4_8 : (op (op c910 c900) c910) = (op (op c910 c901) c910))).trans ((s4_417 c910 c901) : (op (op c910 c901) c910) = (i1 c901 c910)))
    have s4_534 : c900 = c901 := ((((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) (op (i1 c900 c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op h (op (i1 c900 c910) (op c910 (i1 c900 c910))))) s4_533) : (op (i1 c900 c910) (op (i1 c900 c910) (op c910 (i1 c900 c910)))) = (op (i1 c901 c910) (op (i1 c900 c910) (op c910 (i1 c900 c910)))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op h (op c910 (i1 c900 c910))))) s4_533) : (op (i1 c901 c910) (op (i1 c900 c910) (op c910 (i1 c900 c910)))) = (op (i1 c901 c910) (op (i1 c901 c910) (op c910 (i1 c900 c910)))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op (i1 c901 c910) (op c910 h)))) s4_533) : (op (i1 c901 c910) (op (i1 c901 c910) (op c910 (i1 c900 c910)))) = (op (i1 c901 c910) (op (i1 c901 c910) (op c910 (i1 c901 c910)))))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) (op (i1 c901 c910) (op c910 (i1 c901 c910)))) = c901))
    exact (s4_534 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x1 x0) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x1 x0) x1) x1) x0 (e4 x1 (op (op x1 x0) x1))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x1) = x2)
  have e9 : ∀ (x0 x1 : M), (op (op x0 (i2 x1 x0)) x0) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 (i2 x1 x0)) x0) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op (op x0 x1) x0) x0) = x1)
  have e11 : ∀ (x0 x2 : M), (op x0 (i2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (i2 h x0)), (e9 x0 h)⟩) (op x0 (i2 (op x2 x0) x0)) x2 (e9 x0 (op x2 x0))
  have e12 : ∀ (x0 x1 : M), (op x0 (i2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e11 x0 x1) : (op x0 (i2 (op x1 x0) x0)) = x1)
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x0 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x0 (op x1 x0))), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d1 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op x0 (op x0 (op x1 x0))) = (d1 x0 x1))
  have e44 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x1)) (e19 x2 x1).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x1)) x1) = (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x1)).trans ((e6 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op x2 (op x2 (op x1 x2)))) x1) = x2))
  have e45 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (op x3 x1) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x1)), (e44 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (op x3 x1) x1)) x3 (e44 x0 x1 (op x3 x1))
  obtain ⟨d2, e46⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x1)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e46 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x0 (op x0 x1)) (d1 x0 x1)) x1)).trans ((e44 x0 x1 x0) : (op (op (op x0 (op x0 x1)) (d1 x0 x1)) x1) = x0))
  have e49 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e46 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x0 x1) (op (op x0 x1) x1)) (d1 (op x0 x1) x1))).trans ((e45 (op x0 x1) x1 x0) : (op (op (op x0 x1) (op (op x0 x1) x1)) (d1 (op x0 x1) x1)) = x0))
  have e67 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (i2 h x0))) (e48 x1 x0).symm) : (op x0 (i2 x1 x0)) = (op x0 (i2 (op (d2 x1 x0) x0) x0))).trans ((e12 x0 (d2 x1 x0)) : (op x0 (i2 (op (d2 x1 x0) x0) x0)) = (d2 x1 x0)))
  have e69 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 x0 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e48 x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (d2 x1 x0) x0)))).trans ((e19 x0 (d2 x1 x0)) : (op x0 (op x0 (op (d2 x1 x0) x0))) = (d1 x0 (d2 x1 x0))))
  have e74 : ∀ (x0 x1 x2 : M), (op (op (op (d2 x0 x1) x0) (d1 x2 x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (d2 x0 x1) h) (d1 x2 x1)) x1)) (e48 x0 x1).symm) : (op (op (op (d2 x0 x1) x0) (d1 x2 x1)) x1) = (op (op (op (d2 x0 x1) (op (d2 x0 x1) x1)) (d1 x2 x1)) x1)).trans ((e44 (d2 x0 x1) x1 x2) : (op (op (op (d2 x0 x1) (op (d2 x0 x1) x1)) (d1 x2 x1)) x1) = x2))
  have e77 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) (op x0 (op x1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 (op x1 x0)))) (e19 x0 x1).symm) : (d2 (d1 x0 x1) (op x0 (op x1 x0))) = (d2 (op x0 (op x0 (op x1 x0))) (op x0 (op x1 x0)))).trans ((e49 x0 (op x0 (op x1 x0))) : (d2 (op x0 (op x0 (op x1 x0))) (op x0 (op x1 x0))) = x0))
  have e142 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i2 x0 x1))) (e67 x1 x0).symm) : (d2 (d2 x0 x1) (i2 x0 x1)) = (d2 (op x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e49 x1 (i2 x0 x1)) : (d2 (op x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e173 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 (d2 x1 x0)) (d1 x2 x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d1 x2 x1)) x1)) (e69 x0 x1).symm) : (op (op (d1 x0 (d2 x1 x0)) (d1 x2 x1)) x1) = (op (op (op x0 (op x0 x1)) (d1 x2 x1)) x1)).trans ((e44 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (d1 x2 x1)) x1) = x2))
  have e176 : ∀ (x0 x1 x3 : M), (d1 (op (op (d1 x0 (d2 x1 x0)) x3) x1) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (d1 x0 (d2 x1 x0)) h) x1)) (fun (h : M) => ⟨(d1 h x1), (e173 x0 x1 h)⟩) (d1 (op (op (d1 x0 (d2 x1 x0)) x3) x1) x1) x3 (e173 x0 x1 (op (op (d1 x0 (d2 x1 x0)) x3) x1))
  have e177 : ∀ (x0 x1 x2 : M), (d1 (op (op (d1 x0 (d2 x1 x0)) x2) x1) x1) = x2 := fun x0 x1 x2 => ((e176 x0 x1 x2) : (d1 (op (op (d1 x0 (d2 x1 x0)) x2) x1) x1) = x2)
  have e237 : ∀ (x0 x1 : M), (op (op x0 (d1 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (d1 x1 x0)) x0)) (e48 x0 x0).symm) : (op (op x0 (d1 x1 x0)) x0) = (op (op (op (d2 x0 x0) x0) (d1 x1 x0)) x0)).trans ((e74 x0 x0 x1) : (op (op (op (d2 x0 x0) x0) (d1 x1 x0)) x0) = x1))
  have e251 : ∀ (x0 x1 : M), (i2 x0 x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e237 x1 x0).symm) : (i2 x0 x1) = (i2 (op (op x1 (d1 x0 x1)) x1) x1)).trans ((e10 x1 (d1 x0 x1)) : (i2 (op (op x1 (d1 x0 x1)) x1) x1) = (d1 x0 x1)))
  have e289 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d2 x0 x1) h)) (e251 x0 x1).symm) : (d2 (d2 x0 x1) (d1 x0 x1)) = (d2 (d2 x0 x1) (i2 x0 x1))).trans ((e142 x0 x1) : (d2 (d2 x0 x1) (i2 x0 x1)) = x1))
  have e297 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((((e49 (d1 x0 (d2 x1 x0)) x0).symm : (d1 x0 (d2 x1 x0)) = (d2 (op (d1 x0 (d2 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e49 (op (d1 x0 (d2 x1 x0)) x0) x1).symm) : (d2 (op (d1 x0 (d2 x1 x0)) x0) x0) = (d2 (d2 (op (op (d1 x0 (d2 x1 x0)) x0) x1) x1) x0))).trans ((congrArg (fun (h : M) => (d2 (d2 (op (op (d1 x0 (d2 x1 x0)) x0) x1) x1) h)) (e177 x0 x1 x0).symm) : (d2 (d2 (op (op (d1 x0 (d2 x1 x0)) x0) x1) x1) x0) = (d2 (d2 (op (op (d1 x0 (d2 x1 x0)) x0) x1) x1) (d1 (op (op (d1 x0 (d2 x1 x0)) x0) x1) x1)))).trans ((e289 (op (op (d1 x0 (d2 x1 x0)) x0) x1) x1) : (d2 (d2 (op (op (d1 x0 (d2 x1 x0)) x0) x1) x1) (d1 (op (op (d1 x0 (d2 x1 x0)) x0) x1) x1)) = x1))
  have e305 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1 x0) := fun x0 x1 => (((e297 x1 (op x0 x1)).symm : (op x0 x1) = (d1 x1 (d2 (op x0 x1) x1))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e49 x0 x1)) : (d1 x1 (d2 (op x0 x1) x1)) = (d1 x1 x0)))
  have e307 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 x0 (op x1 h))) (e48 x0 x1).symm) : (d2 x0 (op x1 x0)) = (d2 x0 (op x1 (op (d2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d2 h (op x1 (op (d2 x0 x1) x1)))) (e297 x1 x0).symm) : (d2 x0 (op x1 (op (d2 x0 x1) x1))) = (d2 (d1 x1 (d2 x0 x1)) (op x1 (op (d2 x0 x1) x1))))).trans ((e77 x1 (d2 x0 x1)) : (d2 (d1 x1 (d2 x0 x1)) (op x1 (op (d2 x0 x1) x1))) = x1))
  have e321 : ∀ (x0 x1 : M), (d2 x0 (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e305 x1 x0).symm) : (d2 x0 (d1 x0 x1)) = (d2 x0 (op x1 x0))).trans ((e307 x0 x1) : (d2 x0 (op x1 x0)) = x1))
  have e327 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 x0 x1) h)) (e321 x0 x1).symm) : (d1 (d1 x0 x1) x1) = (d1 (d1 x0 x1) (d2 x0 (d1 x0 x1)))).trans ((e297 (d1 x0 x1) x0) : (d1 (d1 x0 x1) (d2 x0 (d1 x0 x1))) = x0))
  have e341 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => (((((e305 x1 x0).symm : (d1 x0 x1) = (op x1 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e327 x1 x0).symm) : (op x1 x0) = (op (d1 (d1 x1 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e305 x0 (d1 x1 x0)).symm) : (op (d1 (d1 x1 x0) x0) x0) = (op (op x0 (d1 x1 x0)) x0))).trans ((e237 x0 x1) : (op (op x0 (d1 x1 x0)) x0) = x1))
  have e342 : ∀ (x0 x1 : M), (d2 x0 x1) = x0 := fun x0 x1 => (((e341 x1 (d2 x0 x1)).symm : (d2 x0 x1) = (d1 x1 (d2 x0 x1))).trans ((e297 x1 x0) : (d1 x1 (d2 x0 x1)) = x0))
  have e343 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e342 x0 x1).symm : x0 = (d2 x0 x1)).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e341 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (d1 x0 x1)))).trans ((e321 x0 x1) : (d2 x0 (d1 x0 x1)) = x1))
  intro ua ub
  exact (e343 ua ua).symm.trans (e343 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op x0 (op x0 (op x2 x0)))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

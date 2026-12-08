import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) x1) (op x2 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) x1) (op x2 x1)) := e0
  have j2 : ∀ (c910 c911 c912 c900 c901 : M), (op (op c910 (op (op c910 c911) c912)) c900) = (op (op c910 (op (op c910 c911) c912)) c901) → c900 = c901 := by
    intro c910 c911 c912 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x0 x1) x2)) x3) x0) x0) (op x1 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op (op x0 x1) x2)) x3) x0) x0) (op x1 x0)) = x3)
    have s2_4 : (op (op c910 (op (op c910 c911) c912)) c900) = (op (op c910 (op (op c910 c911) c912)) c901) := (hyp : (op (op c910 (op (op c910 c911) c912)) c900) = (op (op c910 (op (op c910 c911) c912)) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c911 c912 c900).symm : c900 = (op (op (op (op (op c910 (op (op c910 c911) c912)) c900) c910) c910) (op c911 c910))).trans ((congrArg (fun (h : M) => (op (op (op h c910) c910) (op c911 c910))) s2_4) : (op (op (op (op (op c910 (op (op c910 c911) c912)) c900) c910) c910) (op c911 c910)) = (op (op (op (op (op c910 (op (op c910 c911) c912)) c901) c910) c910) (op c911 c910)))).trans ((s2_3 c910 c911 c912 c901) : (op (op (op (op (op c910 (op (op c910 c911) c912)) c901) c910) c910) (op c911 c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M → M, ∀ (x1 x2 x3 x4 : M), (op (op x1 (op (op x1 x2) x3)) (i1 x4 x1 x2 x3)) = x4 :=
    ⟨fun x4 x1 x2 x3 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op (op x1 x2) x3)) x0)) (fun a b h => j2 x1 x2 x3 a b h) x4), fun x1 x2 x3 x4 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op (op x1 x2) x3)) x0)) (fun a b h => j2 x1 x2 x3 a b h) x4)⟩
  have e3 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op x1 (op (op x1 x2) x3)) x0) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => j2 x1 x2 x3 (i1 (op (op x1 (op (op x1 x2) x3)) x0) x1 x2 x3) x0 (e2 x1 x2 x3 (op (op x1 (op (op x1 x2) x3)) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x0 x1) x2)) x3) x0) x0) (op x1 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op (op x0 x1) x2)) x3) x0) x0) (op x1 x0)) = x3)
  have e6 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op x0 (op (op x0 x1) x2)) x3) x0 x1 x2) = x3 := fun x0 x1 x2 x3 => ((e3 x3 x0 x1 x2) : (i1 (op (op x0 (op (op x0 x1) x2)) x3) x0 x1 x2) = x3)
  have e10 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op (op x0 x1) x2)) (i1 x4 x0 x1 x2)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (i1 h x0 x1 x2)) (fun (h : M) => ⟨(op (op x0 (op (op x0 x1) x2)) h), (e6 x0 x1 x2 h)⟩) (op (op x0 (op (op x0 x1) x2)) (i1 x4 x0 x1 x2)) x4 (e6 x0 x1 x2 (i1 x4 x0 x1 x2))
  obtain ⟨d1, e11⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op x1 (op (op x1 x2) x3)) x0) := ⟨fun x0 x1 x2 x3 => (op (op x1 (op (op x1 x2) x3)) x0), fun x0 x1 x2 x3 => rfl⟩
  have e12 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 x1) x2)) x3) = (d1 x3 x0 x1 x2) := fun x0 x1 x2 x3 => ((e11 x3 x0 x1 x2).symm : (op (op x0 (op (op x0 x1) x2)) x3) = (d1 x3 x0 x1 x2))
  have e14 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2 x3) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => (((e11 (i1 x0 x1 x2 x3) x1 x2 x3) : (d1 (i1 x0 x1 x2 x3) x1 x2 x3) = (op (op x1 (op (op x1 x2) x3)) (i1 x0 x1 x2 x3))).trans ((e10 x1 x2 x3 x0) : (op (op x1 (op (op x1 x2) x3)) (i1 x0 x1 x2 x3)) = x0))
  have e21 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2 x3) x1) x1) (op x2 x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) (op x2 x1))) (e12 x1 x2 x3 x0).symm) : (op (op (op (d1 x0 x1 x2 x3) x1) x1) (op x2 x1)) = (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) x1) (op x2 x1))).trans ((e4 x1 x2 x3 x0) : (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) x1) (op x2 x1)) = x0))
  have e22 : ∀ (x1 x2 x3 x4 : M), (op (op (d1 (op x4 (op x2 x1)) x1 x2 x3) x1) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x2 x1))) (fun (h : M) => ⟨(op (op (d1 h x1 x2 x3) x1) x1), (e21 h x1 x2 x3)⟩) (op (op (d1 (op x4 (op x2 x1)) x1 x2 x3) x1) x1) x4 (e21 (op x4 (op x2 x1)) x1 x2 x3)
  obtain ⟨d2, e23⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op (d1 x0 x1 x2 x0) x1) x1) := ⟨fun x0 x1 x2 => (op (op (d1 x0 x1 x2 x0) x1) x1), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1 x2) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x1))) (e23 x0 x1 x2)) : (op (d2 x0 x1 x2) (op x2 x1)) = (op (op (op (d1 x0 x1 x2 x0) x1) x1) (op x2 x1))).trans ((e21 x0 x1 x2 x0) : (op (op (op (d1 x0 x1 x2 x0) x1) x1) (op x2 x1)) = x0))
  have e26 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x2 x1) = x0 := fun x0 x1 x2 => (((e23 (op x0 (op x1 x2)) x2 x1) : (d2 (op x0 (op x1 x2)) x2 x1) = (op (op (d1 (op x0 (op x1 x2)) x2 x1 (op x0 (op x1 x2))) x2) x2)).trans ((e22 x2 x1 (op x0 (op x1 x2)) x0) : (op (op (d1 (op x0 (op x1 x2)) x2 x1 (op x0 (op x1 x2))) x2) x2) = x0))
  have e27 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 (op x0 (op x1 x2)) x2 x1 x3) x2) x2) = x0 := fun x0 x1 x2 x3 => ((e22 x2 x1 x3 x0) : (op (op (d1 (op x0 (op x1 x2)) x2 x1 x3) x2) x2) = x0)
  have e46 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op x1 x2) (d2 x3 x2 x1)) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d2 x0 (op x1 x2) (d2 x3 x2 x1)) h)) (e25 x3 x2 x1).symm) : (op (d2 x0 (op x1 x2) (d2 x3 x2 x1)) x3) = (op (d2 x0 (op x1 x2) (d2 x3 x2 x1)) (op (d2 x3 x2 x1) (op x1 x2)))).trans ((e25 x0 (op x1 x2) (d2 x3 x2 x1)) : (op (d2 x0 (op x1 x2) (d2 x3 x2 x1)) (op (d2 x3 x2 x1) (op x1 x2))) = x0))
  obtain ⟨d4, e67⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (op (op x0 x1) (op x2 x1)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x2 x1)), fun x0 x1 x2 => rfl⟩
  have e68 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d4 x0 x1 x2) := fun x0 x1 x2 => ((e67 x0 x1 x2).symm : (op (op x0 x1) (op x2 x1)) = (d4 x0 x1 x2))
  have e99 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op x1 x2) (op x3 x2)) (d4 x3 x2 x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d2 x0 (op x1 x2) (op x3 x2)) h)) (e68 x3 x2 x1).symm) : (op (d2 x0 (op x1 x2) (op x3 x2)) (d4 x3 x2 x1)) = (op (d2 x0 (op x1 x2) (op x3 x2)) (op (op x3 x2) (op x1 x2)))).trans ((e25 x0 (op x1 x2) (op x3 x2)) : (op (d2 x0 (op x1 x2) (op x3 x2)) (op (op x3 x2) (op x1 x2))) = x0))
  have e118 : ∀ (x1 x2 x3 x4 : M), (op (op (op (d1 x4 x2 x1 x3) x2) x2) (op x1 x2)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (d1 h x2 x1 x3) x2) x2)) (fun (h : M) => ⟨(op h (op x1 x2)), (e27 h x1 x2 x3)⟩) (op (op (op (d1 x4 x2 x1 x3) x2) x2) (op x1 x2)) x4 (e27 (op (op (d1 x4 x2 x1 x3) x2) x2) x1 x2 x3)
  have e119 : ∀ (x0 x1 x2 x3 : M), (d4 (op (d1 x0 x1 x2 x3) x1) x1 x2) = x0 := fun x0 x1 x2 x3 => (((e68 (op (d1 x0 x1 x2 x3) x1) x1 x2).symm : (d4 (op (d1 x0 x1 x2 x3) x1) x1 x2) = (op (op (op (d1 x0 x1 x2 x3) x1) x1) (op x2 x1))).trans ((e118 x2 x1 x3 x0) : (op (op (op (d1 x0 x1 x2 x3) x1) x1) (op x2 x1)) = x0))
  have e145 : ∀ (x1 x2 x3 x4 : M), (d1 (d4 (op x4 x1) x1 x2) x1 x2 x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d4 (op h x1) x1 x2)) (fun (h : M) => ⟨(d1 h x1 x2 x3), (e119 h x1 x2 x3)⟩) (d1 (d4 (op x4 x1) x1 x2) x1 x2 x3) x4 (e119 (d4 (op x4 x1) x1 x2) x1 x2 x3)
  have e146 : ∀ (x0 x1 x2 x3 : M), (d1 (d4 (op x0 x1) x1 x2) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => ((e145 x1 x2 x3 x0) : (d1 (d4 (op x0 x1) x1 x2) x1 x2 x3) = x0)
  have e165 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2 x3) = (d1 x0 x1 x2 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2 x3)) (e119 x0 x1 x2 x4).symm) : (d1 x0 x1 x2 x3) = (d1 (d4 (op (d1 x0 x1 x2 x4) x1) x1 x2) x1 x2 x3)).trans ((e146 (d1 x0 x1 x2 x4) x1 x2 x3) : (d1 (d4 (op (d1 x0 x1 x2 x4) x1) x1 x2) x1 x2 x3) = (d1 x0 x1 x2 x4)))
  have e178 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i1 x0 x1 x2 x3) x1 x2 x4) = x0 := fun x0 x1 x2 x3 x4 => (((e165 (i1 x0 x1 x2 x3) x1 x2 x3 x4).symm : (d1 (i1 x0 x1 x2 x3) x1 x2 x4) = (d1 (i1 x0 x1 x2 x3) x1 x2 x3)).trans ((e14 x0 x1 x2 x3) : (d1 (i1 x0 x1 x2 x3) x1 x2 x3) = x0))
  have e199 : ∀ (x1 x2 x3 x4 : M), (d2 (op x4 x3) (op x1 x2) (d2 x3 x2 x1)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x3)) (fun (h : M) => ⟨(d2 h (op x1 x2) (d2 x3 x2 x1)), (e46 h x1 x2 x3)⟩) (d2 (op x4 x3) (op x1 x2) (d2 x3 x2 x1)) x4 (e46 (op x4 x3) x1 x2 x3)
  obtain ⟨d6, e200⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d2 x0 (op x0 x0) (d2 x1 x0 x0)) := ⟨fun x0 x1 => (d2 x0 (op x0 x0) (d2 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e202 : ∀ (x0 x1 : M), (op (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e200 x0 x1)) : (op (d6 x0 x1) x1) = (op (d2 x0 (op x0 x0) (d2 x1 x0 x0)) x1)).trans ((e46 x0 x0 x0 x1) : (op (d2 x0 (op x0 x0) (d2 x1 x0 x0)) x1) = x0))
  have e203 : ∀ (x0 x1 : M), (d6 (op x0 x1) x1) = x0 := fun x0 x1 => (((e200 (op x0 x1) x1) : (d6 (op x0 x1) x1) = (d2 (op x0 x1) (op (op x0 x1) (op x0 x1)) (d2 x1 (op x0 x1) (op x0 x1)))).trans ((e199 (op x0 x1) (op x0 x1) x1 x0) : (d2 (op x0 x1) (op (op x0 x1) (op x0 x1)) (d2 x1 (op x0 x1) (op x0 x1))) = x0))
  have e228 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 x1) x2)) = (d6 (d1 x3 x0 x1 x2) x3) := fun x0 x1 x2 x3 => (((e203 (op x0 (op (op x0 x1) x2)) x3).symm : (op x0 (op (op x0 x1) x2)) = (d6 (op (op x0 (op (op x0 x1) x2)) x3) x3)).trans ((congrArg (fun (h : M) => (d6 h x3)) (e12 x0 x1 x2 x3)) : (d6 (op (op x0 (op (op x0 x1) x2)) x3) x3) = (d6 (d1 x3 x0 x1 x2) x3)))
  obtain ⟨d8, e401⟩ : ∃ d8 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d8 x0 x1 x2 x3) = (d2 x0 (op x1 x2) (op x3 x2)) := ⟨fun x0 x1 x2 x3 => (d2 x0 (op x1 x2) (op x3 x2)), fun x0 x1 x2 x3 => rfl⟩
  have e402 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (op x1 x2) (op x3 x2)) = (d8 x0 x1 x2 x3) := fun x0 x1 x2 x3 => ((e401 x0 x1 x2 x3).symm : (d2 x0 (op x1 x2) (op x3 x2)) = (d8 x0 x1 x2 x3))
  have e403 : ∀ (x0 x1 x2 x3 : M), (op (d8 x0 x1 x2 x3) (d4 x3 x2 x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d4 x3 x2 x1))) (e401 x0 x1 x2 x3)) : (op (d8 x0 x1 x2 x3) (d4 x3 x2 x1)) = (op (d2 x0 (op x1 x2) (op x3 x2)) (d4 x3 x2 x1))).trans ((e99 x0 x1 x2 x3) : (op (d2 x0 (op x1 x2) (op x3 x2)) (d4 x3 x2 x1)) = x0))
  have e506 : ∀ (x0 x1 x2 x3 : M), (d2 (d6 (d1 x0 x1 x2 x3) x0) x3 (op x1 x2)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x3 (op x1 x2))) (e228 x1 x2 x3 x0).symm) : (d2 (d6 (d1 x0 x1 x2 x3) x0) x3 (op x1 x2)) = (d2 (op x1 (op (op x1 x2) x3)) x3 (op x1 x2))).trans ((e26 x1 (op x1 x2) x3) : (d2 (op x1 (op (op x1 x2) x3)) x3 (op x1 x2)) = x1))
  have e536 : ∀ (x0 x1 x2 x3 x4 : M), (d2 (d6 (d1 x0 x1 x2 x3) x0) x4 (op x1 x2)) = x1 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d2 (d6 h x0) x4 (op x1 x2))) (e165 x0 x1 x2 x4 x3).symm) : (d2 (d6 (d1 x0 x1 x2 x3) x0) x4 (op x1 x2)) = (d2 (d6 (d1 x0 x1 x2 x4) x0) x4 (op x1 x2))).trans ((e506 x0 x1 x2 x4) : (d2 (d6 (d1 x0 x1 x2 x4) x0) x4 (op x1 x2)) = x1))
  have e561 : ∀ (x0 x1 x2 x3 x4 : M), (d8 (d6 (d1 x0 x1 x2 x3) x0) x4 x2 x1) = x1 := fun x0 x1 x2 x3 x4 => (((e402 (d6 (d1 x0 x1 x2 x3) x0) x4 x2 x1).symm : (d8 (d6 (d1 x0 x1 x2 x3) x0) x4 x2 x1) = (d2 (d6 (d1 x0 x1 x2 x3) x0) (op x4 x2) (op x1 x2))).trans ((e536 x0 x1 x2 x3 (op x4 x2)) : (d2 (d6 (d1 x0 x1 x2 x3) x0) (op x4 x2) (op x1 x2)) = x1))
  have e565 : ∀ (x0 x1 x2 x3 x4 : M), (d8 (d6 x0 (i1 x0 x1 x2 x3)) x4 x2 x1) = x1 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d8 (d6 h (i1 x0 x1 x2 x3)) x4 x2 x1)) (e178 x0 x1 x2 x3 x0).symm) : (d8 (d6 x0 (i1 x0 x1 x2 x3)) x4 x2 x1) = (d8 (d6 (d1 (i1 x0 x1 x2 x3) x1 x2 x0) (i1 x0 x1 x2 x3)) x4 x2 x1)).trans ((e561 (i1 x0 x1 x2 x3) x1 x2 x0 x4) : (d8 (d6 (d1 (i1 x0 x1 x2 x3) x1 x2 x0) (i1 x0 x1 x2 x3)) x4 x2 x1) = x1))
  have e574 : ∀ (x0 x1 x2 x3 : M), (d8 (op x0 (op (op x0 x1) x2)) x3 x1 x0) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d8 h x3 x1 x0)) (e228 x0 x1 x2 x0)) : (d8 (op x0 (op (op x0 x1) x2)) x3 x1 x0) = (d8 (d6 (d1 x0 x0 x1 x2) x0) x3 x1 x0)).trans ((e561 x0 x0 x1 x2 x3) : (d8 (d6 (d1 x0 x0 x1 x2) x0) x3 x1 x0) = x0))
  have e576 : ∀ (x0 x1 x2 x3 x4 : M), (op x0 (d4 x0 x1 x2)) = (d6 x3 (i1 x3 x0 x1 x4)) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op h (d4 x0 x1 x2))) (e565 x3 x0 x1 x4 x2).symm) : (op x0 (d4 x0 x1 x2)) = (op (d8 (d6 x3 (i1 x3 x0 x1 x4)) x2 x1 x0) (d4 x0 x1 x2))).trans ((e403 (d6 x3 (i1 x3 x0 x1 x4)) x2 x1 x0) : (op (d8 (d6 x3 (i1 x3 x0 x1 x4)) x2 x1 x0) (d4 x0 x1 x2)) = (d6 x3 (i1 x3 x0 x1 x4))))
  have e601 : ∀ (x0 x1 x2 x3 : M), (op x0 (d4 x0 x1 x2)) = (op x0 (op (op x0 x1) x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d4 x0 x1 x2))) (e574 x0 x1 x3 x2).symm) : (op x0 (d4 x0 x1 x2)) = (op (d8 (op x0 (op (op x0 x1) x3)) x2 x1 x0) (d4 x0 x1 x2))).trans ((e403 (op x0 (op (op x0 x1) x3)) x2 x1 x0) : (op (d8 (op x0 (op (op x0 x1) x3)) x2 x1 x0) (d4 x0 x1 x2)) = (op x0 (op (op x0 x1) x3))))
  have e759 : ∀ (x0 x1 x2 x3 x4 : M), (op (op x0 (d4 x0 x1 x2)) (i1 x3 x0 x1 x4)) = x3 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op h (i1 x3 x0 x1 x4))) (e576 x0 x1 x2 x3 x4)) : (op (op x0 (d4 x0 x1 x2)) (i1 x3 x0 x1 x4)) = (op (d6 x3 (i1 x3 x0 x1 x4)) (i1 x3 x0 x1 x4))).trans ((e202 x3 (i1 x3 x0 x1 x4)) : (op (d6 x3 (i1 x3 x0 x1 x4)) (i1 x3 x0 x1 x4)) = x3))
  have e2564 : ∀ (x0 x1 x2 x3 x4 : M), (op x0 x1) = (op x0 (d4 x0 (d4 x0 x2 x3) x4)) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op x0 h)) (e759 x0 x2 x3 x1 x0).symm) : (op x0 x1) = (op x0 (op (op x0 (d4 x0 x2 x3)) (i1 x1 x0 x2 x0)))).trans ((e601 x0 (d4 x0 x2 x3) x4 (i1 x1 x0 x2 x0)).symm : (op x0 (op (op x0 (d4 x0 x2 x3)) (i1 x1 x0 x2 x0))) = (op x0 (d4 x0 (d4 x0 x2 x3) x4))))
  have e2765 : ∀ (x0 x1 x2 x3 x4 x5 x6 : M), (op (op x0 (d4 x0 x1 x2)) (d4 (op x0 (d4 x0 x1 x2)) (d4 (op x0 (d4 x0 x1 x2)) x3 x4) x5)) = x6 := fun x0 x1 x2 x3 x4 x5 x6 => (((e2564 (op x0 (d4 x0 x1 x2)) (i1 x6 x0 x1 x0) x3 x4 x5).symm : (op (op x0 (d4 x0 x1 x2)) (d4 (op x0 (d4 x0 x1 x2)) (d4 (op x0 (d4 x0 x1 x2)) x3 x4) x5)) = (op (op x0 (d4 x0 x1 x2)) (i1 x6 x0 x1 x0))).trans ((e759 x0 x1 x2 x6 x0) : (op (op x0 (d4 x0 x1 x2)) (i1 x6 x0 x1 x0)) = x6))
  intro ua ub
  exact (e2765 ua ua ua ua ua ua ua).symm.trans (e2765 ua ua ua ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) x0) x1) x1) (op x2 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

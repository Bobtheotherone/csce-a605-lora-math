import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 x0) (op x0 x1)))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 x0) (op x0 x1)))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0)))) x0) = x2)
    have s2_4 : (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)) := (hyp : (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c910 (op c910 c900)) (op (op c900 c900) (op c900 c910)))) c910)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 (op c910 c900)) h)) c910)) s2_4) : (op (op c910 (op (op c910 (op c910 c900)) (op (op c900 c900) (op c900 c910)))) c910) = (op (op c910 (op (op c910 (op c910 c900)) (op (op c901 c901) (op c901 c910)))) c910))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op (op c910 (op c910 c900)) (op (op c901 c901) (op c901 c910)))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x0) (op x0 x1)) x1) x0 (e2 x1 (op (op x0 x0) (op x0 x1)))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 c911)) (op (op c900 c900) (op c900 c910))) = (op (op c910 (op c910 c911)) (op (op c901 c901) (op c901 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0)))) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x0) (op x0 x1)) x1) = x0)
    have s4_8 : (op (op c910 (op c910 c911)) (op (op c900 c900) (op c900 c910))) = (op (op c910 (op c910 c911)) (op (op c901 c901) (op c901 c910))) := (hyp : (op (op c910 (op c910 c911)) (op (op c900 c900) (op c900 c910))) = (op (op c910 (op c910 c911)) (op (op c901 c901) (op c901 c910))))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 x1)) h)) x0)) (s4_6 x2 x0).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 x1)) (op (op (i1 x2 x0) (i1 x2 x0)) (op (i1 x2 x0) x0)))) x0)).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op x0 (op (op x0 (op x0 x1)) (op (op (i1 x2 x0) (i1 x2 x0)) (op (i1 x2 x0) x0)))) x0) = (i1 x2 x0)))
    have s4_15 : c900 = c901 := ((((((s4_7 c900 c910).symm : c900 = (i1 (op (op c900 c900) (op c900 c910)) c910)).trans ((s4_11 c910 c911 (op (op c900 c900) (op c900 c910))).symm : (i1 (op (op c900 c900) (op c900 c910)) c910) = (op (op c910 (op (op c910 (op c910 c911)) (op (op c900 c900) (op c900 c910)))) c910))).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s4_8) : (op (op c910 (op (op c910 (op c910 c911)) (op (op c900 c900) (op c900 c910)))) c910) = (op (op c910 (op (op c910 (op c910 c911)) (op (op c901 c901) (op c901 c910)))) c910))).trans ((s4_11 c910 c911 (op (op c901 c901) (op c901 c910))) : (op (op c910 (op (op c910 (op c910 c911)) (op (op c901 c901) (op c901 c910)))) c910) = (i1 (op (op c901 c901) (op c901 c910)) c910))).trans ((s4_7 c901 c910) : (i1 (op (op c901 c901) (op c901 c910)) c910) = c901))
    exact (s4_15 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 x2)) (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (op (i2 x3 x1 x2) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) (op (op x0 x0) (op x0 x1)))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) (op (op x0 x0) (op x0 x1)))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x1 (op x1 x2)) (op (op x0 x0) (op x0 x1))) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x1 (op x1 x2)) (op (op x0 x0) (op x0 x1))) x1 x2) x0 (e4 x1 x2 (op (op x1 (op x1 x2)) (op (op x0 x0) (op x0 x1))))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0)))) x0) = x2)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0))) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0))) x0 x1) = x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op x0 x0) (op x0 x1)) = (d1 x0 x1))
  have e24 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x0 x1)) (d1 x2 x0)) x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 (op x0 x1)) h) x0 x1)) (e13 x2 x0).symm) : (i2 (op (op x0 (op x0 x1)) (d1 x2 x0)) x0 x1) = (i2 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0))) x0 x1)).trans ((e10 x0 x1 x2) : (i2 (op (op x0 (op x0 x1)) (op (op x2 x2) (op x2 x0))) x0 x1) = x2))
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 (op x1 x2)) (d1 x0 x1)) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 x2)) (d1 x0 x1)), fun x0 x1 x2 => rfl⟩
  have e27 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d1 x2 x0)) = (d2 x2 x0 x1) := fun x0 x1 x2 => ((e26 x2 x0 x1).symm : (op (op x0 (op x0 x1)) (d1 x2 x0)) = (d2 x2 x0 x1))
  have e31 : ∀ (x0 x1 x3 : M), (d1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 (op (op x0 (op x0 x1)) h) x0 x1)) (fun (h : M) => ⟨(d1 h x0), (e24 x0 x1 h)⟩) (d1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1) x0) x3 (e24 x0 x1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1))
  have e32 : ∀ (x0 x1 x2 : M), (d1 (i2 (op (op x0 (op x0 x1)) x2) x0 x1) x0) = x2 := fun x0 x1 x2 => ((e31 x0 x1 x2) : (d1 (i2 (op (op x0 (op x0 x1)) x2) x0 x1) x0) = x2)
  have e45 : ∀ (x0 x1 x3 : M), (i2 (op (op x0 (op x0 x1)) (d1 x3 x0)) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(i2 (op (op x0 (op x0 x1)) h) x0 x1), (e32 x0 x1 h)⟩) (i2 (op (op x0 (op x0 x1)) (d1 x3 x0)) x0 x1) x3 (e32 x0 x1 (d1 x3 x0))
  obtain ⟨d3, e46⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i2 (op (op x1 (op x1 x0)) x0) x1 x0) := ⟨fun x0 x1 => (i2 (op (op x1 (op x1 x0)) x0) x1 x0), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e46 x0 x1)) : (d1 (d3 x0 x1) x1) = (d1 (i2 (op (op x1 (op x1 x0)) x0) x1 x0) x1)).trans ((e32 x1 x0 x0) : (d1 (i2 (op (op x1 (op x1 x0)) x0) x1 x0) x1) = x0))
  have e49 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e46 (d1 x0 x1) x1) : (d3 (d1 x0 x1) x1) = (i2 (op (op x1 (op x1 (d1 x0 x1))) (d1 x0 x1)) x1 (d1 x0 x1))).trans ((e45 x1 (d1 x0 x1) x0) : (i2 (op (op x1 (op x1 (d1 x0 x1))) (d1 x0 x1)) x1 (d1 x0 x1)) = x0))
  have e58 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d2 (d3 x2 x0) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e48 x2 x0).symm) : (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x1)) (d1 (d3 x2 x0) x0))).trans ((e27 x0 x1 (d3 x2 x0)) : (op (op x0 (op x0 x1)) (d1 (d3 x2 x0) x0)) = (d2 (d3 x2 x0) x0 x1)))
  have e72 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op x0 (d2 h x0 x2)) x0)) (e49 x1 x0).symm) : (op (op x0 (d2 x1 x0 x2)) x0) = (op (op x0 (d2 (d3 (d1 x1 x0) x0) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e58 x0 x2 (d1 x1 x0)).symm) : (op (op x0 (d2 (d3 (d1 x1 x0) x0) x0 x2)) x0) = (op (op x0 (op (op x0 (op x0 x2)) (d1 x1 x0))) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 x2)) h)) x0)) (e13 x1 x0).symm) : (op (op x0 (op (op x0 (op x0 x2)) (d1 x1 x0))) x0) = (op (op x0 (op (op x0 (op x0 x2)) (op (op x1 x1) (op x1 x0)))) x0))).trans ((e6 x0 x2 x1) : (op (op x0 (op (op x0 (op x0 x2)) (op (op x1 x1) (op x1 x0)))) x0) = x1))
  have e73 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d2 h x0 x2)), (e72 x0 h x2)⟩) (op x0 (d2 (op x3 x0) x0 x2)) x3 (e72 x0 (op x3 x0) x2)
  obtain ⟨d4, e74⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (d2 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e76 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e74 x0 x1)) : (op (d4 x0 x1) x1) = (op (op x1 (d2 x0 x1 x0)) x1)).trans ((e72 x1 x0 x0) : (op (op x1 (d2 x0 x1 x0)) x1) = x0))
  have e77 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e74 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (op x1 (d2 (op x0 x1) x1 (op x0 x1)))).trans ((e73 x1 (op x0 x1) x0) : (op x1 (d2 (op x0 x1) x1 (op x0 x1))) = x0))
  have e78 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e73 x0 x2 x1) : (op x0 (d2 (op x1 x0) x0 x2)) = x1)
  have e79 : ∀ (x0 x2 x3 : M), (d2 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d2 h x0 x2), (e72 x0 h x2)⟩) (d2 (op (op x0 x3) x0) x0 x2) x3 (e72 x0 (op (op x0 x3) x0) x2)
  have e80 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e79 x0 x2 x1) : (d2 (op (op x0 x1) x0) x0 x2) = x1)
  have e109 : ∀ (x0 x1 x2 : M), (d4 x0 (d2 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (d2 (op x0 x1) x1 x2))) (e78 x1 x0 x2).symm) : (d4 x0 (d2 (op x0 x1) x1 x2)) = (d4 (op x1 (d2 (op x0 x1) x1 x2)) (d2 (op x0 x1) x1 x2))).trans ((e77 x1 (d2 (op x0 x1) x1 x2)) : (d4 (op x1 (d2 (op x0 x1) x1 x2)) (d2 (op x0 x1) x1 x2)) = x1))
  have e115 : ∀ (x0 x1 x2 : M), (d2 (d2 (d3 x0 x0) x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0 x2)) (e58 x0 x1 x0).symm) : (d2 (d2 (d3 x0 x0) x0 x1) x0 x2) = (d2 (op (op x0 (op x0 x1)) x0) x0 x2)).trans ((e80 x0 (op x0 x1) x2) : (d2 (op (op x0 (op x0 x1)) x0) x0 x2) = (op x0 x1)))
  have e117 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = (d2 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e72 x1 x0 x3).symm) : (d2 x0 x1 x2) = (d2 (op (op x1 (d2 x0 x1 x3)) x1) x1 x2)).trans ((e80 x1 (d2 x0 x1 x3) x2) : (d2 (op (op x1 (d2 x0 x1 x3)) x1) x1 x2) = (d2 x0 x1 x3)))
  obtain ⟨d5, e151⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e153 : ∀ (x0 x1 : M), (d4 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e151 x1 x0)) : (d4 x0 (d5 x1 x0)) = (d4 x0 (d2 (op x0 x1) x1 x1))).trans ((e109 x0 x1 x1) : (d4 x0 (d2 (op x0 x1) x1 x1)) = x1))
  have e162 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e153 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d4 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e76 x1 (d5 x0 x1)) : (op (d4 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e319 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e115 x0 x1 x0).symm : (op x0 x1) = (d2 (d2 (d3 x0 x0) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d2 h x0 x0)) (e117 (d3 x0 x0) x0 x2 x1).symm) : (d2 (d2 (d3 x0 x0) x0 x1) x0 x0) = (d2 (d2 (d3 x0 x0) x0 x2) x0 x0))).trans ((e115 x0 x2 x0) : (d2 (d2 (d3 x0 x0) x0 x2) x0 x0) = (op x0 x2)))
  have e334 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e319 x0 (d5 x0 x2) x1).symm : (op x0 x1) = (op x0 (d5 x0 x2))).trans ((e162 x0 x2) : (op x0 (d5 x0 x2)) = x2))
  intro ua ub
  exact (e334 ua ua ua).symm.trans (e334 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 x0) (op x0 x1)))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

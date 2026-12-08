import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 (op c910 c900)) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c910 c900)) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c910 c900)) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 (op c910 c900)) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 (op c910 c900)) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) x0) (op x0 x0))) (s4_6 x0 x1).symm) : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x0 x2)) x0) (op x0 x0))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x0 x2)) x0) (op x0 x0)) = x2))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s4_10 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_24 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_16 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_16 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_32 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_24 (op x0 (op x0 x1)) x0).symm : x0 = (op (op (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((s4_16 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_32 c900 c900).symm : c900 = c900).trans ((s4_32 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op (i2 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x0 x1)) x1) x0 (e4 x1 (op x0 (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x0 x1)) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) (i1 x1 x0))) (e7 x0 x1).symm) : (i2 (op x0 x1) (i1 x1 x0)) = (i2 (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0))).trans ((e10 x0 (i1 x1 x0)) : (i2 (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0)) = x0))
  have e21 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) (op x0 (op x3 (op x0 x0)))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) (op x0 h)) x0), (e6 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) (op x0 (op x3 (op x0 x0)))) x0) x3 (e6 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e22 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x1 x0)) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e25 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e22 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x1 (op x0 (op x1 x1)))) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e21 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x1 (op x0 (op x1 x1)))) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e26 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 (op x2 (op x0 x0)))) x0) = x2 := fun x0 x1 x2 => ((e21 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op x0 (op x2 (op x0 x0)))) x0) = x2)
  have e27 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (op x0 (op (op x3 x0) (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (op x0 h)), (e6 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (op x0 (op (op x3 x0) (op x0 x0)))) x3 (e6 x0 x1 (op (op x3 x0) (op x0 x0)))
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e28 x1 x0).symm : (op (op x0 (op x0 x1)) (op x0 x1)) = (d2 x1 x0))
  have e31 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((e28 (op (op x0 x1) (op x1 x1)) x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = (op (op x1 (op x1 (op (op x0 x1) (op x1 x1)))) (op x1 (op (op x0 x1) (op x1 x1))))).trans ((e27 x1 (op (op x0 x1) (op x1 x1)) x0) : (op (op x1 (op x1 (op (op x0 x1) (op x1 x1)))) (op x1 (op (op x0 x1) (op x1 x1)))) = x0))
  have e45 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e24 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  obtain ⟨d3, e63⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e64 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e63 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e65 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e63 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x1)) x1)).trans ((e31 x0 x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = x0))
  have e84 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e64 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e25 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e114 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e45 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e25 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e234 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e114 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e114 (d1 x3 x2) x1 x2)
  obtain ⟨d5, e235⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e237 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e235 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e114 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e238 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e235 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e234 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e246 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e237 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d5 x0 x1) x1) (op x1 x1))).trans ((e24 (d5 x0 x1) x1) : (op (d1 (d5 x0 x1) x1) (op x1 x1)) = (d5 x0 x1)))
  have e259 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e84 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d1 (d3 x0 x1) x1) x1)).trans ((e238 (d3 x0 x1) x1) : (d5 (d1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e531 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 (d5 x2 x0))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) (op x0 h)) x0)) (e246 x2 x0).symm) : (op (op (op x0 (op x0 x1)) (op x0 (d5 x2 x0))) x0) = (op (op (op x0 (op x0 x1)) (op x0 (op x2 (op x0 x0)))) x0)).trans ((e26 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op x0 (op x2 (op x0 x0)))) x0) = x2))
  have e532 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (op x0 (d5 (op x3 x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (op x0 (d5 h x0))), (e531 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (op x0 (d5 (op x3 x0) x0))) x3 (e531 x0 x1 (op x3 x0))
  obtain ⟨d6, e533⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op x1 (op x1 x0)) (op x1 (d5 x0 x1))) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (op x1 (d5 x0 x1))), fun x0 x1 => rfl⟩
  have e535 : ∀ (x0 x1 : M), (op (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e533 x0 x1)) : (op (d6 x0 x1) x1) = (op (op (op x1 (op x1 x0)) (op x1 (d5 x0 x1))) x1)).trans ((e531 x1 x0 x0) : (op (op (op x1 (op x1 x0)) (op x1 (d5 x0 x1))) x1) = x0))
  have e536 : ∀ (x0 x1 : M), (d6 (op x0 x1) x1) = x0 := fun x0 x1 => (((e533 (op x0 x1) x1) : (d6 (op x0 x1) x1) = (op (op x1 (op x1 (op x0 x1))) (op x1 (d5 (op x0 x1) x1)))).trans ((e532 x1 (op x0 x1) x0) : (op (op x1 (op x1 (op x0 x1))) (op x1 (d5 (op x0 x1) x1))) = x0))
  have e538 : ∀ (x0 x1 x3 : M), (op x0 (d5 (op (op (op x0 (op x0 x1)) x3) x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (fun (h : M) => ⟨(op x0 (d5 h x0)), (e531 x0 x1 h)⟩) (op x0 (d5 (op (op (op x0 (op x0 x1)) x3) x0) x0)) x3 (e531 x0 x1 (op (op (op x0 (op x0 x1)) x3) x0))
  have e539 : ∀ (x0 x1 x2 : M), (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e259 (op (op x0 (op x0 x1)) x2) x0).symm) : (op x0 (d3 (op (op x0 (op x0 x1)) x2) x0)) = (op x0 (d5 (op (op (op x0 (op x0 x1)) x2) x0) x0))).trans ((e538 x0 x1 x2) : (op x0 (d5 (op (op (op x0 (op x0 x1)) x2) x0) x0)) = x2))
  obtain ⟨d7, e662⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (op x1 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e663 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (d7 x1 x0) := fun x0 x1 => ((e662 x1 x0).symm : (op (op x0 (op x0 x1)) x1) = (d7 x1 x0))
  have e664 : ∀ (x0 x1 : M), (op x0 (d3 (d7 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d3 h x0))) (e662 x1 x0)) : (op x0 (d3 (d7 x1 x0) x0)) = (op x0 (d3 (op (op x0 (op x0 x1)) x1) x0))).trans ((e539 x0 x1 x1) : (op x0 (d3 (op (op x0 (op x0 x1)) x1) x0)) = x1))
  have e702 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d7 x1 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e664 x0 x1).symm) : (op (op x0 x1) x1) = (op (op x0 x1) (op x0 (d3 (d7 x1 x0) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d3 (d7 x1 x0) x0)))) (e664 x0 x1).symm) : (op (op x0 x1) (op x0 (d3 (d7 x1 x0) x0))) = (op (op x0 (op x0 (d3 (d7 x1 x0) x0))) (op x0 (d3 (d7 x1 x0) x0))))).trans ((e29 x0 (d3 (d7 x1 x0) x0)) : (op (op x0 (op x0 (d3 (d7 x1 x0) x0))) (op x0 (d3 (d7 x1 x0) x0))) = (d2 (d3 (d7 x1 x0) x0) x0))).trans ((e65 (d7 x1 x0) x0) : (d2 (d3 (d7 x1 x0) x0) x0) = (d7 x1 x0)))
  have e720 : ∀ (x0 x1 : M), (d7 x0 (i2 x1 x0)) = (op x1 x0) := fun x0 x1 => (((e663 (i2 x1 x0) x0).symm : (d7 x0 (i2 x1 x0)) = (op (op (i2 x1 x0) (op (i2 x1 x0) x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e9 x1 x0)) : (op (op (i2 x1 x0) (op (i2 x1 x0) x0)) x0) = (op x1 x0)))
  have e833 : ∀ (x0 x1 : M), (d6 (d7 x0 x1) x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x0)) (e702 x1 x0).symm) : (d6 (d7 x0 x1) x0) = (d6 (op (op x1 x0) x0) x0)).trans ((e536 (op x1 x0) x0) : (d6 (op (op x1 x0) x0) x0) = (op x1 x0)))
  have e914 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((((e833 x1 (i2 x0 x1)).symm : (op (i2 x0 x1) x1) = (d6 (d7 x1 (i2 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e720 x1 x0)) : (d6 (d7 x1 (i2 x0 x1)) x1) = (d6 (op x0 x1) x1))).trans ((e536 x0 x1) : (d6 (op x0 x1) x1) = x0))
  have e920 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => ((((e914 (op x0 x1) (i1 x1 x0)).symm : (op x0 x1) = (op (i2 (op x0 x1) (i1 x1 x0)) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (op h (i1 x1 x0))) (e14 x0 x1)) : (op (i2 (op x0 x1) (i1 x1 x0)) (i1 x1 x0)) = (op x0 (i1 x1 x0)))).trans ((e7 x0 x1) : (op x0 (i1 x1 x0)) = x1))
  have e951 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e920 (d6 x1 x0) x0).symm : x0 = (op (d6 x1 x0) x0)).trans ((e535 x1 x0) : (op (d6 x1 x0) x0) = x1))
  intro ua ub
  exact (e951 ua ua).symm.trans (e951 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x2 x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x2 x2)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x2 x2)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op c900 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op h (op c900 c900)) c910) c910)) s2_4) : (op (op (op (op c910 c900) (op c900 c900)) c910) c910) = (op (op (op (op c910 c901) (op c900 c900)) c910) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op c910 c901) (op c900 c900)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) (op c911 c911)) = (op (op c910 c901) (op c911 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x2 x2)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s4_8 : (op (op c910 c900) (op c911 c911)) = (op (op c910 c901) (op c911 c911)) := (hyp : (op (op c910 c900) (op c911 c911)) = (op (op c910 c901) (op c911 c911)))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x1)) x2) x2) = (i1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x1)) x2) x2)) (s4_6 x2 x0).symm) : (op (op (op x0 (op x1 x1)) x2) x2) = (op (op (op (op x2 (i1 x0 x2)) (op x1 x1)) x2) x2)).trans ((s4_5 x2 (i1 x0 x2) x1) : (op (op (op (op x2 (i1 x0 x2)) (op x1 x1)) x2) x2) = (i1 x0 x2)))
    have s4_25 : ∀ (x0 : M), (i1 (op c910 c900) x0) = (i1 (op c910 c901) x0) := fun x0 => ((((s4_9 (op c910 c900) c911 x0).symm : (i1 (op c910 c900) x0) = (op (op (op (op c910 c900) (op c911 c911)) x0) x0)).trans ((congrArg (fun (h : M) => (op (op h x0) x0)) s4_8) : (op (op (op (op c910 c900) (op c911 c911)) x0) x0) = (op (op (op (op c910 c901) (op c911 c911)) x0) x0))).trans ((s4_9 (op c910 c901) c911 x0) : (op (op (op (op c910 c901) (op c911 c911)) x0) x0) = (i1 (op c910 c901) x0)))
    have s4_30 : c900 = c901 := ((((s4_7 c910 c900).symm : c900 = (i1 (op c910 c900) c910)).trans ((s4_25 c910) : (i1 (op c910 c900) c910) = (i1 (op c910 c901) c910))).trans ((s4_7 c910 c901) : (i1 (op c910 c901) c910) = c901))
    exact (s4_30 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i2 x3 x1 x2)) (op x2 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op x2 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op x2 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x2 x2)) x0) x0) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (i2 x1 x0 x2)) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e4 x0 x2 x1) : (op (op x0 (i2 x1 x0 x2)) (op x2 x2)) = x1)
  have e13 : ∀ (x0 x2 x3 : M), (op x0 (i2 (op x3 (op x2 x2)) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x2 x2))) (fun (h : M) => ⟨(op x0 (i2 h x0 x2)), (e9 x0 h x2)⟩) (op x0 (i2 (op x3 (op x2 x2)) x0 x2)) x3 (e9 x0 (op x3 (op x2 x2)) x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (i2 x0 x0 x1)) := ⟨fun x0 x1 => (op x0 (i2 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e14 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op x0 (i2 x0 x0 x1)) (op x1 x1))).trans ((e9 x0 x0 x1) : (op (op x0 (i2 x0 x0 x1)) (op x1 x1)) = x0))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e14 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op x0 (op x1 x1)) (i2 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x1))).trans ((e13 (op x0 (op x1 x1)) x1 x0) : (op (op x0 (op x1 x1)) (i2 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x1)) = x0))
  have e22 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e16 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e31 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e22 x1 x2).symm) : (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = (op (d1 x0 x1) (op x1 x1))).trans ((e16 x0 x1) : (op (d1 x0 x1) (op x1 x1)) = x0))
  have e33 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e22 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e17 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (op x0 (i1 x0 (d1 x0 x1))) = (d2 x0 x1) := fun x0 x1 => ((e45 x0 x1).symm : (op x0 (i1 x0 (d1 x0 x1))) = (d2 x0 x1))
  have e47 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e45 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e33 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e54 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e47 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0 x1) x1) (op x1 x1))).trans ((e16 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e58 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (d1 x1 x2))) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (d1 x1 x2)))) (e47 x0 x2).symm) : (op x0 (i1 x1 (d1 x1 x2))) = (op (d1 (d2 x0 x2) x2) (i1 x1 (d1 x1 x2)))).trans ((e31 (d2 x0 x2) x2 x1) : (op (d1 (d2 x0 x2) x2) (i1 x1 (d1 x1 x2))) = (d2 x0 x2)))
  have e62 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x0) = (i1 x0 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e46 x0 x1).symm) : (i1 (d2 x0 x1) x0) = (i1 (op x0 (i1 x0 (d1 x0 x1))) x0)).trans ((e8 x0 (i1 x0 (d1 x0 x1))) : (i1 (op x0 (i1 x0 (d1 x0 x1))) x0) = (i1 x0 (d1 x0 x1))))
  have e87 : ∀ (x0 x1 x2 : M), (op (op (d2 (op x0 x1) x2) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x0) x0)) (e54 (op x0 x1) x2).symm) : (op (op (d2 (op x0 x1) x2) x0) x0) = (op (op (op (op x0 x1) (op x2 x2)) x0) x0)).trans ((e6 x0 x1 x2) : (op (op (op (op x0 x1) (op x2 x2)) x0) x0) = x1))
  have e88 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 (op x3 x0)) x2) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (d2 (op x0 h) x2) x0), (e87 x0 h x2)⟩) (op (d2 (op x0 (op x3 x0)) x2) x0) x3 (e87 x0 (op x3 x0) x2)
  obtain ⟨d3, e89⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 (op x1 x0) x0) x1) := ⟨fun x0 x1 => (op (d2 (op x1 x0) x0) x1), fun x0 x1 => rfl⟩
  have e90 : ∀ (x0 x1 : M), (op (d2 (op x0 x1) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e89 x1 x0).symm : (op (d2 (op x0 x1) x1) x0) = (d3 x1 x0))
  have e92 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e89 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (d2 (op x1 (op x0 x1)) (op x0 x1)) x1)).trans ((e88 x1 (op x0 x1) x0) : (op (d2 (op x1 (op x0 x1)) (op x0 x1)) x1) = x0))
  have e93 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 (op x1 x0)) x2) x0) = x1 := fun x0 x1 x2 => ((e88 x0 x2 x1) : (op (d2 (op x0 (op x1 x0)) x2) x0) = x1)
  have e94 : ∀ (x0 x2 x3 : M), (d2 (op x0 (op (op x3 x0) x0)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(d2 (op x0 h) x2), (e87 x0 h x2)⟩) (d2 (op x0 (op (op x3 x0) x0)) x2) x3 (e87 x0 (op (op x3 x0) x0) x2)
  have e95 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op (op x1 x0) x0)) x2) = x1 := fun x0 x1 x2 => ((e94 x0 x2 x1) : (d2 (op x0 (op (op x1 x0) x0)) x2) = x1)
  have e96 : ∀ (x0 x2 x3 : M), (op x0 (op (op (d2 x3 x2) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (d2 h x2) x0) x0)) (fun (h : M) => ⟨(op x0 h), (e87 x0 h x2)⟩) (op x0 (op (op (d2 x3 x2) x0) x0)) x3 (e87 x0 (op (op (d2 x3 x2) x0) x0) x2)
  have e97 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d2 x1 x2) x0) x0)) = x1 := fun x0 x1 x2 => ((e96 x0 x2 x1) : (op x0 (op (op (d2 x1 x2) x0) x0)) = x1)
  have e138 : ∀ (x0 x1 : M), (op (d2 (d2 x0 x0) x1) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (d2 h x1) x0)) (e58 x0 x0 x0).symm) : (op (d2 (d2 x0 x0) x1) x0) = (op (d2 (op x0 (i1 x0 (d1 x0 x0))) x1) x0)).trans ((congrArg (fun (h : M) => (op (d2 (op x0 h) x1) x0)) (e22 x0 x0).symm) : (op (d2 (op x0 (i1 x0 (d1 x0 x0))) x1) x0) = (op (d2 (op x0 (op x0 x0)) x1) x0))).trans ((e93 x0 x0 x1) : (op (d2 (op x0 (op x0 x0)) x1) x0) = x0))
  have e173 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e97 x0 x0 x2).symm) : (d2 x0 x1) = (d2 (op x0 (op (op (d2 x0 x2) x0) x0)) x1)).trans ((e95 x0 (d2 x0 x2) x1) : (d2 (op x0 (op (op (d2 x0 x2) x0) x0)) x1) = (d2 x0 x2)))
  have e182 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e173 x0 x2 x1).symm) : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x2) x2)).trans ((e47 x0 x2) : (d1 (d2 x0 x2) x2) = x0))
  have e187 : ∀ (x0 x1 x2 : M), (op x0 x0) = (i1 x1 (d1 x1 x2)) := fun x0 x1 x2 => ((((e22 x0 (d2 x1 x2)) : (op x0 x0) = (i1 (d2 x1 x2) (d1 (d2 x1 x2) x0))).trans ((congrArg (fun (h : M) => (i1 (d2 x1 x2) h)) (e182 x1 x2 x0)) : (i1 (d2 x1 x2) (d1 (d2 x1 x2) x0)) = (i1 (d2 x1 x2) x1))).trans ((e62 x1 x2) : (i1 (d2 x1 x2) x1) = (i1 x1 (d1 x1 x2))))
  have e218 : ∀ (x0 x1 : M), (d2 (d2 x0 x0) x1) = (d3 x0 x0) := fun x0 x1 => (((e92 (d2 (d2 x0 x0) x1) x0).symm : (d2 (d2 x0 x0) x1) = (d3 (op (d2 (d2 x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e138 x0 x1)) : (d3 (op (d2 (d2 x0 x0) x1) x0) x0) = (d3 x0 x0)))
  have e223 : ∀ (x0 x1 x2 : M), (op (d2 (d2 x0 x1) x2) x0) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 h x2) x0)) (e173 x0 x0 x1).symm) : (op (d2 (d2 x0 x1) x2) x0) = (op (d2 (d2 x0 x0) x2) x0)).trans ((e138 x0 x2) : (op (d2 (d2 x0 x0) x2) x0) = x0))
  have e228 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => (((e22 x0 x0) : (op x0 x0) = (i1 x0 (d1 x0 x0))).trans ((e187 x1 x0 x0).symm : (i1 x0 (d1 x0 x0)) = (op x1 x1)))
  have e239 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (op x1 x1) x1) := fun x0 x1 => (((e228 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e54 (op x1 x1) x1) : (op (op x1 x1) (op x1 x1)) = (d2 (op x1 x1) x1)))
  have e292 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => ((((e54 x0 x0).symm : (d2 x0 x0) = (op x0 (op x0 x0))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (e223 x0 x1 x0).symm) : (op x0 (op x0 x0)) = (op x0 (op (op (d2 (d2 x0 x1) x0) x0) x0)))).trans ((e97 x0 (d2 x0 x1) x0) : (op x0 (op (op (d2 (d2 x0 x1) x0) x0) x0)) = (d2 x0 x1)))
  have e296 : ∀ (x0 x1 : M), (i1 x0 (d1 x0 x1)) = (op x0 x0) := fun x0 x1 => (((((e62 x0 x1).symm : (i1 x0 (d1 x0 x1)) = (i1 (d2 x0 x1) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e292 x0 x1).symm) : (i1 (d2 x0 x1) x0) = (i1 (d2 x0 x0) x0))).trans ((e62 x0 x0) : (i1 (d2 x0 x0) x0) = (i1 x0 (d1 x0 x0)))).trans ((e22 x0 x0).symm : (i1 x0 (d1 x0 x0)) = (op x0 x0)))
  have e308 : ∀ (x0 x1 : M), (d3 x0 x0) = (op (op x1 x1) x0) := fun x0 x1 => (((e90 x0 x0).symm : (d3 x0 x0) = (op (d2 (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e239 x1 x0).symm) : (op (d2 (op x0 x0) x0) x0) = (op (op x1 x1) x0)))
  have e416 : ∀ (x0 x1 : M), (d2 (op x0 (d3 x0 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x1)) (e308 x0 x0)) : (d2 (op x0 (d3 x0 x0)) x1) = (d2 (op x0 (op (op x0 x0) x0)) x1)).trans ((e95 x0 x0 x1) : (d2 (op x0 (op (op x0 x0) x0)) x1) = x0))
  have e512 : ∀ (x1 x2 : M), (op (d2 x2 x1) (d3 (d2 x2 x1) (d2 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op h (d3 h h)), (e416 h x1)⟩) (op (d2 x2 x1) (d3 (d2 x2 x1) (d2 x2 x1))) x2 (e416 (d2 x2 x1) x1)
  obtain ⟨d4, e513⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (d3 x0 x0)) := ⟨fun x0 => (op x0 (d3 x0 x0)), fun x0 => rfl⟩
  have e514 : ∀ (x0 : M), (op x0 (d3 x0 x0)) = (d4 x0) := fun x0 => ((e513 x0).symm : (op x0 (d3 x0 x0)) = (d4 x0))
  have e515 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e513 x0)) : (d2 (d4 x0) x1) = (d2 (op x0 (d3 x0 x0)) x1)).trans ((e416 x0 x1) : (d2 (op x0 (d3 x0 x0)) x1) = x0))
  have e516 : ∀ (x0 x1 : M), (d4 (d2 x0 x1)) = x0 := fun x0 x1 => (((e513 (d2 x0 x1)) : (d4 (d2 x0 x1)) = (op (d2 x0 x1) (d3 (d2 x0 x1) (d2 x0 x1)))).trans ((e512 x1 x0) : (op (d2 x0 x1) (d3 (d2 x0 x1) (d2 x0 x1))) = x0))
  have e530 : ∀ (x0 : M), (op (d4 x0) (d4 x0)) = (i1 x0 (d4 x0)) := fun x0 => ((((e296 (d4 x0) x0).symm : (op (d4 x0) (d4 x0)) = (i1 (d4 x0) (d1 (d4 x0) x0))).trans ((e62 (d4 x0) x0).symm : (i1 (d4 x0) (d1 (d4 x0) x0)) = (i1 (d2 (d4 x0) x0) (d4 x0)))).trans ((congrArg (fun (h : M) => (i1 h (d4 x0))) (e515 x0 x0)) : (i1 (d2 (d4 x0) x0) (d4 x0)) = (i1 x0 (d4 x0))))
  have e531 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = (d4 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) x0))) (e515 x1 x0).symm) : (op x0 (op (op x1 x0) x0)) = (op x0 (op (op (d2 (d4 x1) x0) x0) x0))).trans ((e97 x0 (d4 x1) x0) : (op x0 (op (op (d2 (d4 x1) x0) x0) x0)) = (d4 x1)))
  have e532 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e515 x0 x0).symm) : (d1 x0 x1) = (d1 (d2 (d4 x0) x0) x1)).trans ((e182 (d4 x0) x0 x1) : (d1 (d2 (d4 x0) x0) x1) = (d4 x0)))
  have e534 : ∀ (x0 x1 : M), (op (d2 x0 x1) (d4 x0)) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h x1) (d4 x0))) (e515 x0 x0).symm) : (op (d2 x0 x1) (d4 x0)) = (op (d2 (d2 (d4 x0) x0) x1) (d4 x0))).trans ((e223 (d4 x0) x0 x1) : (op (d2 (d2 (d4 x0) x0) x1) (d4 x0)) = (d4 x0)))
  have e537 : ∀ (x0 : M), (d4 (d3 x0 x0)) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e218 x0 x0).symm) : (d4 (d3 x0 x0)) = (d4 (d2 (d2 x0 x0) x0))).trans ((e516 (d2 x0 x0) x0) : (d4 (d2 (d2 x0 x0) x0)) = (d2 x0 x0)))
  have e550 : ∀ (x0 x1 : M), (d2 x0 x0) = (d4 (op (op x1 x1) x0)) := fun x0 x1 => (((e537 x0).symm : (d2 x0 x0) = (d4 (d3 x0 x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e308 x0 x1)) : (d4 (d3 x0 x0)) = (d4 (op (op x1 x1) x0))))
  have e575 : ∀ (x0 : M), (i1 x0 (d4 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 x0 h)) (e532 x0 x0).symm) : (i1 x0 (d4 x0)) = (i1 x0 (d1 x0 x0))).trans ((e296 x0 x0) : (i1 x0 (d1 x0 x0)) = (op x0 x0)))
  have e626 : ∀ (x0 : M), (op x0 (d4 (d4 x0))) = (d4 (d4 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h (d4 (d4 x0)))) (e515 x0 x0).symm) : (op x0 (d4 (d4 x0))) = (op (d2 (d4 x0) x0) (d4 (d4 x0)))).trans ((e534 (d4 x0) x0) : (op (d2 (d4 x0) x0) (d4 (d4 x0))) = (d4 (d4 x0))))
  have e678 : ∀ (x0 : M), (op (d4 x0) (d4 x0)) = (op x0 x0) := fun x0 => (((e530 x0) : (op (d4 x0) (d4 x0)) = (i1 x0 (d4 x0))).trans ((e575 x0) : (i1 x0 (d4 x0)) = (op x0 x0)))
  have e723 : ∀ (x0 x1 : M), (d4 (op (op x0 x0) (d4 x1))) = x1 := fun x0 x1 => (((e550 (d4 x1) x0).symm : (d4 (op (op x0 x0) (d4 x1))) = (d2 (d4 x1) (d4 x1))).trans ((e515 x1 (d4 x1)) : (d2 (d4 x1) (d4 x1)) = x1))
  obtain ⟨d5, e745⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (op x0 x0) (d4 x0)) := ⟨fun x0 => (op (op x0 x0) (d4 x0)), fun x0 => rfl⟩
  have e747 : ∀ (x0 : M), (d4 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e745 x0)) : (d4 (d5 x0)) = (d4 (op (op x0 x0) (d4 x0)))).trans ((e723 x0 x0) : (d4 (op (op x0 x0) (d4 x0))) = x0))
  have e766 : ∀ (x0 x1 : M), (d2 x0 x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e747 x0).symm) : (d2 x0 x1) = (d2 (d4 (d5 x0)) x1)).trans ((e515 (d5 x0) x1) : (d2 (d4 (d5 x0)) x1) = (d5 x0)))
  have e771 : ∀ (x0 x1 : M), (op (d2 (d5 x0) x1) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (d2 (d5 x0) x1) h)) (e747 x0).symm) : (op (d2 (d5 x0) x1) x0) = (op (d2 (d5 x0) x1) (d4 (d5 x0)))).trans ((e534 (d5 x0) x1) : (op (d2 (d5 x0) x1) (d4 (d5 x0))) = (d4 (d5 x0)))).trans ((e747 x0) : (d4 (d5 x0)) = x0))
  have e806 : ∀ (x0 : M), (op (d5 (d5 x0)) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e766 (d5 x0) x0).symm) : (op (d5 (d5 x0)) x0) = (op (d2 (d5 x0) x0) x0)).trans ((e771 x0 x0) : (op (d2 (d5 x0) x0) x0) = x0))
  have e809 : ∀ (x0 : M), (d3 x0 x0) = (d5 (d5 x0)) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e806 x0).symm) : (d3 x0 x0) = (d3 (op (d5 (d5 x0)) x0) x0)).trans ((e92 (d5 (d5 x0)) x0) : (d3 (op (d5 (d5 x0)) x0) x0) = (d5 (d5 x0))))
  have e813 : ∀ (x0 : M), (op x0 (d5 (d5 x0))) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e809 x0).symm) : (op x0 (d5 (d5 x0))) = (op x0 (d3 x0 x0))).trans ((e514 x0) : (op x0 (d3 x0 x0)) = (d4 x0)))
  have e823 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d5 (d5 x1)) := fun x0 x1 => (((e308 x1 x0).symm : (op (op x0 x0) x1) = (d3 x1 x1)).trans ((e809 x1) : (d3 x1 x1) = (d5 (d5 x1))))
  have e828 : ∀ (x0 : M), (d5 (d5 (d5 (d5 x0)))) = (d4 x0) := fun x0 => (((((((congrArg (fun (h : M) => (d5 (d5 h))) (e766 (d5 x0) x0).symm) : (d5 (d5 (d5 (d5 x0)))) = (d5 (d5 (d2 (d5 x0) x0)))).trans ((congrArg (fun (h : M) => (d5 (d5 h))) (e54 (d5 x0) x0).symm) : (d5 (d5 (d2 (d5 x0) x0))) = (d5 (d5 (op (d5 x0) (op x0 x0)))))).trans ((congrArg (fun (h : M) => (d5 (d5 (op h (op x0 x0))))) (e766 x0 x0).symm) : (d5 (d5 (op (d5 x0) (op x0 x0)))) = (d5 (d5 (op (d2 x0 x0) (op x0 x0)))))).trans ((congrArg (fun (h : M) => (d5 (d5 (op h (op x0 x0))))) (e54 x0 x0).symm) : (d5 (d5 (op (d2 x0 x0) (op x0 x0)))) = (d5 (d5 (op (op x0 (op x0 x0)) (op x0 x0)))))).trans ((e823 x0 (op (op x0 (op x0 x0)) (op x0 x0))).symm : (d5 (d5 (op (op x0 (op x0 x0)) (op x0 x0)))) = (op (op x0 x0) (op (op x0 (op x0 x0)) (op x0 x0))))).trans ((e531 (op x0 x0) x0) : (op (op x0 x0) (op (op x0 (op x0 x0)) (op x0 x0))) = (d4 x0)))
  have e829 : ∀ (x0 : M), (d5 (d5 (d5 x0))) = (d4 (d4 x0)) := fun x0 => (((e747 (d5 (d5 (d5 x0)))).symm : (d5 (d5 (d5 x0))) = (d4 (d5 (d5 (d5 (d5 x0)))))).trans ((congrArg (fun (h : M) => (d4 h)) (e828 x0)) : (d4 (d5 (d5 (d5 (d5 x0))))) = (d4 (d4 x0))))
  have e843 : ∀ (x0 : M), (op (d5 x0) (d4 (d4 x0))) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op (d5 x0) h)) (e829 x0).symm) : (op (d5 x0) (d4 (d4 x0))) = (op (d5 x0) (d5 (d5 (d5 x0))))).trans ((e813 (d5 x0)) : (op (d5 x0) (d5 (d5 (d5 x0)))) = (d4 (d5 x0)))).trans ((e747 x0) : (d4 (d5 x0)) = x0))
  have e855 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((((((e678 x0).symm : (op x0 x0) = (op (d4 x0) (d4 x0))).trans ((e678 (d4 x0)).symm : (op (d4 x0) (d4 x0)) = (op (d4 (d4 x0)) (d4 (d4 x0))))).trans ((congrArg (fun (h : M) => (op (d4 (d4 x0)) h)) (e626 x0).symm) : (op (d4 (d4 x0)) (d4 (d4 x0))) = (op (d4 (d4 x0)) (op x0 (d4 (d4 x0)))))).trans ((congrArg (fun (h : M) => (op (d4 (d4 x0)) (op h (d4 (d4 x0))))) (e843 x0).symm) : (op (d4 (d4 x0)) (op x0 (d4 (d4 x0)))) = (op (d4 (d4 x0)) (op (op (d5 x0) (d4 (d4 x0))) (d4 (d4 x0)))))).trans ((e531 (d4 (d4 x0)) (d5 x0)) : (op (d4 (d4 x0)) (op (op (d5 x0) (d4 (d4 x0))) (d4 (d4 x0)))) = (d4 (d5 x0)))).trans ((e747 x0) : (d4 (d5 x0)) = x0))
  have e861 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e855 x0).symm : x0 = (op x0 x0)).trans ((e228 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e855 x1) : (op x1 x1) = x1))
  intro ua ub
  exact (e861 ua ua).symm.trans (e861 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x2 x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

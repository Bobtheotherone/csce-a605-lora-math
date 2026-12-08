import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) (op (op x0 x2) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) (op (op x0 x2) x0)) (op x1 x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 c900) c900) c900) h) (op c900 c900))) s2_4) : (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) (op c900 c900)) = (op (op (op (op (op c900 c900) c900) c900) (op (op c901 c901) c901)) (op c900 c900)))).trans ((s2_3 c900 c901 c901) : (op (op (op (op (op c900 c900) c900) c900) (op (op c901 c901) c901)) (op c900 c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => j2 (i1 (op (op x0 x0) x0)) x0 (e2 (op (op x0 x0) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_12 : c900 = c901 := ((((s4_5 c900 c900 c910).symm : c900 = (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c910) c900)) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 c900) c900) c900) h) (op c900 c900))) s4_8) : (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c910) c900)) (op c900 c900)) = (op (op (op (op (op c900 c900) c900) c900) (op (op c901 c910) c901)) (op c900 c900)))).trans ((s4_5 c900 c901 c910) : (op (op (op (op (op c900 c900) c900) c900) (op (op c901 c910) c901)) (op c900 c900)) = c901))
    exact (s4_12 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1)
  have e8 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op (op x0 x0) x0)) = x0)
  have e9 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e11 : ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(op (op h h) h), (e8 h)⟩) (op (op (i1 x1) (i1 x1)) (i1 x1)) x1 (e8 (i1 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e14 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e12 x0)) : (i1 (d1 x0)) = (i1 (op (op x0 x0) x0))).trans ((e8 x0) : (i1 (op (op x0 x0) x0)) = x0))
  have e15 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => (((e12 (i1 x0)) : (d1 (i1 x0)) = (op (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e11 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x0) (op (op x1 x2) x1)) (op x0 x0))) (e13 x0).symm) : (op (op (op (d1 x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) (op x0 x0))).trans ((e6 x0 x1 x2) : (op (op (op (op (op x0 x0) x0) x0) (op (op x1 x2) x1)) (op x0 x0)) = x1))
  have e25 : ∀ (x0 x2 x3 : M), (op (op (d1 x0) x0) (op (op (op x3 (op x0 x0)) x2) (op x3 (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (d1 x0) x0) (op (op h x2) h)), (e24 x0 h x2)⟩) (op (op (d1 x0) x0) (op (op (op x3 (op x0 x0)) x2) (op x3 (op x0 x0)))) x3 (e24 x0 (op x3 (op x0 x0)) x2)
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x1) x1) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (op (d1 x1) x1) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op (d1 x0) x0) (d1 x1)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d1 x0) x0) h)) (e13 x1).symm) : (op (op (d1 x0) x0) (d1 x1)) = (op (op (d1 x0) x0) (op (op x1 x1) x1))).trans ((e26 x1 x0).symm : (op (op (d1 x0) x0) (op (op x1 x1) x1)) = (d2 x1 x0)))
  have e28 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e26 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (d1 x1) x1) (op (op x0 x0) x0)) (op x1 x1))).trans ((e24 x1 x0 x0) : (op (op (op (d1 x1) x1) (op (op x0 x0) x0)) (op x1 x1)) = x0))
  have e29 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e26 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (op (d1 x1) x1) (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op x0 (op x1 x1))))).trans ((e25 x1 (op x0 (op x1 x1)) x0) : (op (op (d1 x1) x1) (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) = x0))
  have e37 : ∀ (x0 x1 x2 : M), (i2 x0 x1) = (op (op (op (d1 x2) x2) x0) (op x2 x2)) := fun x0 x1 x2 => (((e24 x2 (i2 x0 x1) x1).symm : (i2 x0 x1) = (op (op (op (d1 x2) x2) (op (op (i2 x0 x1) x1) (i2 x0 x1))) (op x2 x2))).trans ((congrArg (fun (h : M) => (op (op (op (d1 x2) x2) h) (op x2 x2))) (e9 x0 x1)) : (op (op (op (d1 x2) x2) (op (op (i2 x0 x1) x1) (i2 x0 x1))) (op x2 x2)) = (op (op (op (d1 x2) x2) x0) (op x2 x2))))
  have e47 : ∀ (x0 x1 : M), (op (op (d1 x0) x0) x1) = (d2 (i1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d1 x0) x0) h)) (e15 x1).symm) : (op (op (d1 x0) x0) x1) = (op (op (d1 x0) x0) (d1 (i1 x1)))).trans ((e27 x0 (i1 x1)) : (op (op (d1 x0) x0) (d1 (i1 x1))) = (d2 (i1 x1) x0)))
  have e48 : ∀ (x0 : M), (i2 (d2 x0 x0) x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h x0)) (e27 x0 x0).symm) : (i2 (d2 x0 x0) x0) = (i2 (op (op (d1 x0) x0) (d1 x0)) x0)).trans ((e10 (d1 x0) x0) : (i2 (op (op (d1 x0) x0) (d1 x0)) x0) = (d1 x0)))
  have e84 : ∀ (x0 x1 : M), (i2 x0 x1) = (i1 x0) := fun x0 x1 => ((((e37 x0 x1 x0) : (i2 x0 x1) = (op (op (op (d1 x0) x0) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e47 x0 x0)) : (op (op (op (d1 x0) x0) x0) (op x0 x0)) = (op (d2 (i1 x0) x0) (op x0 x0)))).trans ((e28 (i1 x0) x0) : (op (d2 (i1 x0) x0) (op x0 x0)) = (i1 x0)))
  have e85 : ∀ (x0 : M), (i1 (d2 x0 x0)) = (d1 x0) := fun x0 => (((e84 (d2 x0 x0) x0).symm : (i1 (d2 x0 x0)) = (i2 (d2 x0 x0) x0)).trans ((e48 x0) : (i2 (d2 x0 x0) x0) = (d1 x0)))
  have e86 : ∀ (x0 : M), (d1 (d1 x0)) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e85 x0).symm) : (d1 (d1 x0)) = (d1 (i1 (d2 x0 x0)))).trans ((e15 (d2 x0 x0)) : (d1 (i1 (d2 x0 x0))) = (d2 x0 x0)))
  have e88 : ∀ (x0 : M), (op (d1 (d1 x0)) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (e86 x0)) : (op (d1 (d1 x0)) (op x0 x0)) = (op (d2 x0 x0) (op x0 x0))).trans ((e28 x0 x0) : (op (d2 x0 x0) (op x0 x0)) = x0))
  have e91 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((e84 (op (op x0 x1) x0) x1).symm : (i1 (op (op x0 x1) x0)) = (i2 (op (op x0 x1) x0) x1)).trans ((e10 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0))
  have e94 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 x0) := fun x0 x1 => (((e15 (op (op x0 x1) x0)).symm : (op (op x0 x1) x0) = (d1 (i1 (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (d1 h)) (e91 x0 x1)) : (d1 (i1 (op (op x0 x1) x0))) = (d1 x0)))
  have e104 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d1 (d2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e28 x0 x1).symm) : (op x0 (d2 x0 x1)) = (op (op (d2 x0 x1) (op x1 x1)) (d2 x0 x1))).trans ((e94 (d2 x0 x1) (op x1 x1)) : (op (op (d2 x0 x1) (op x1 x1)) (d2 x0 x1)) = (d1 (d2 x0 x1))))
  have e109 : ∀ (x0 x1 : M), (op (d1 x0) (op x0 x1)) = (d1 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 x1))) (e94 x0 x1).symm) : (op (d1 x0) (op x0 x1)) = (op (op (op x0 x1) x0) (op x0 x1))).trans ((e94 (op x0 x1) x0) : (op (op (op x0 x1) x0) (op x0 x1)) = (d1 (op x0 x1))))
  have e173 : ∀ (x0 : M), (d2 (d1 (op x0 x0)) x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e109 x0 x0).symm) : (d2 (d1 (op x0 x0)) x0) = (d2 (op (d1 x0) (op x0 x0)) x0)).trans ((e29 (d1 x0) x0) : (d2 (op (d1 x0) (op x0 x0)) x0) = (d1 x0)))
  have e178 : ∀ (x0 x1 : M), (op (d1 (op x0 x1)) (d1 x0)) = (d1 (d1 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (d1 (op x0 x1)) h)) (e94 x0 x1).symm) : (op (d1 (op x0 x1)) (d1 x0)) = (op (d1 (op x0 x1)) (op (op x0 x1) x0))).trans ((e109 (op x0 x1) x0) : (op (d1 (op x0 x1)) (op (op x0 x1) x0)) = (d1 (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (d1 h)) (e94 x0 x1)) : (d1 (op (op x0 x1) x0)) = (d1 (d1 x0))))
  have e188 : ∀ (x0 x1 : M), (op (d1 (op (i1 x0) x1)) x0) = (d1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (d1 (op (i1 x0) x1)) h)) (e15 x0).symm) : (op (d1 (op (i1 x0) x1)) x0) = (op (d1 (op (i1 x0) x1)) (d1 (i1 x0)))).trans ((e178 (i1 x0) x1) : (op (d1 (op (i1 x0) x1)) (d1 (i1 x0))) = (d1 (d1 (i1 x0))))).trans ((congrArg (fun (h : M) => (d1 h)) (e15 x0)) : (d1 (d1 (i1 x0))) = (d1 x0)))
  have e198 : ∀ (x0 x1 : M), (d1 (op (i1 (op x0 x0)) x1)) = (d1 x0) := fun x0 x1 => ((((e29 (d1 (op (i1 (op x0 x0)) x1)) x0).symm : (d1 (op (i1 (op x0 x0)) x1)) = (d2 (op (d1 (op (i1 (op x0 x0)) x1)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e188 (op x0 x0) x1)) : (d2 (op (d1 (op (i1 (op x0 x0)) x1)) (op x0 x0)) x0) = (d2 (d1 (op x0 x0)) x0))).trans ((e173 x0) : (d2 (d1 (op x0 x0)) x0) = (d1 x0)))
  have e204 : ∀ (x0 x1 : M), (op (i1 (op x0 x0)) x1) = x0 := fun x0 x1 => ((((e14 (op (i1 (op x0 x0)) x1)).symm : (op (i1 (op x0 x0)) x1) = (i1 (d1 (op (i1 (op x0 x0)) x1)))).trans ((congrArg (fun (h : M) => (i1 h)) (e198 x0 x1)) : (i1 (d1 (op (i1 (op x0 x0)) x1))) = (i1 (d1 x0)))).trans ((e14 x0) : (i1 (d1 x0)) = x0))
  have e222 : ∀ (x1 x2 : M), (i1 (op (op x2 x1) (op x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(i1 (op h h)), (e204 h x1)⟩) (i1 (op (op x2 x1) (op x2 x1))) x2 (e204 (op x2 x1) x1)
  have e223 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x0 x1))) = x0 := fun x0 x1 => ((e222 x1 x0) : (i1 (op (op x0 x1) (op x0 x1))) = x0)
  have e269 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e223 x0 x2).symm) : (op x0 x1) = (op (i1 (op (op x0 x2) (op x0 x2))) x1)).trans ((e204 (op x0 x2) x1) : (op (i1 (op (op x0 x2) (op x0 x2))) x1) = (op x0 x2)))
  have e314 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e269 (d2 x0 x1) (op x1 x1) x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) (op x1 x1))).trans ((e28 x0 x1) : (op (d2 x0 x1) (op x1 x1)) = x0))
  have e316 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e269 x0 (op x2 x2) x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 (op x2 x2)) x2)).trans ((e29 x0 x2) : (d2 (op x0 (op x2 x2)) x2) = x0))
  have e318 : ∀ (x0 x1 x2 : M), (d2 (i1 x0) x1) = (d2 (i1 x2) x1) := fun x0 x1 x2 => ((((e47 x1 x0).symm : (d2 (i1 x0) x1) = (op (op (d1 x1) x1) x0)).trans ((e269 (op (d1 x1) x1) x0 x2) : (op (op (d1 x1) x1) x0) = (op (op (d1 x1) x1) x2))).trans ((e47 x1 x2) : (op (op (d1 x1) x1) x2) = (d2 (i1 x2) x1)))
  have e367 : ∀ (x0 x1 x2 : M), (d1 (d2 (d2 x0 x1) x2)) = x0 := fun x0 x1 x2 => (((e104 (d2 x0 x1) x2).symm : (d1 (d2 (d2 x0 x1) x2)) = (op (d2 x0 x1) (d2 (d2 x0 x1) x2))).trans ((e314 x0 x1 (d2 (d2 x0 x1) x2)) : (op (d2 x0 x1) (d2 (d2 x0 x1) x2)) = x0))
  have e377 : ∀ (x0 x1 : M), (d1 (d1 x0)) = (d2 x0 x1) := fun x0 x1 => (((e316 (d1 (d1 x0)) (op x0 x0) x1).symm : (d1 (d1 x0)) = (d2 (op (d1 (d1 x0)) (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e88 x0)) : (d2 (op (d1 (d1 x0)) (op x0 x0)) x1) = (d2 x0 x1)))
  obtain ⟨d3, e423⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d2 x0 x0) x0) := ⟨fun x0 => (d2 (d2 x0 x0) x0), fun x0 => rfl⟩
  have e425 : ∀ (x0 : M), (d1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e423 x0)) : (d1 (d3 x0)) = (d1 (d2 (d2 x0 x0) x0))).trans ((e367 x0 x0 x0) : (d1 (d2 (d2 x0 x0) x0)) = x0))
  have e431 : ∀ (x0 : M), (i1 x0) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e425 x0).symm) : (i1 x0) = (i1 (d1 (d3 x0)))).trans ((e14 (d3 x0)) : (i1 (d1 (d3 x0))) = (d3 x0)))
  have e432 : ∀ (x0 x1 : M), (d2 (d3 x0) x1) = (d1 x0) := fun x0 x1 => (((e377 (d3 x0) x1).symm : (d2 (d3 x0) x1) = (d1 (d1 (d3 x0)))).trans ((congrArg (fun (h : M) => (d1 h)) (e425 x0)) : (d1 (d1 (d3 x0))) = (d1 x0)))
  have e485 : ∀ (x0 x1 : M), (d1 x0) = (d1 x1) := fun x0 x1 => ((((((e432 x0 x0).symm : (d1 x0) = (d2 (d3 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e431 x0).symm) : (d2 (d3 x0) x0) = (d2 (i1 x0) x0))).trans ((e318 x0 x0 x1) : (d2 (i1 x0) x0) = (d2 (i1 x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e431 x1)) : (d2 (i1 x1) x0) = (d2 (d3 x1) x0))).trans ((e432 x1 x0) : (d2 (d3 x1) x0) = (d1 x1)))
  have e490 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((e485 (d3 x1) x0).symm : (d1 x0) = (d1 (d3 x1))).trans ((e425 x1) : (d1 (d3 x1)) = x1))
  intro ua ub
  exact (e490 ua ua).symm.trans (e490 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) (op (op x0 x2) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

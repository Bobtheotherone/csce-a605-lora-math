import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 (op x1 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 (op x1 x0))) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 (op x0 x2))) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 (op x0 x2))) x0) x0) = x2)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c910) (op c900 (op c910 c900))) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) c910) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) c910) (op c900 (op c910 c900))) c910) c910) = (op (op (op (op (op c910 c900) c910) (op c901 (op c910 c901))) c910) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 c900) c910) (op c901 (op c910 c901))) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) (op c900 (op c910 c900))) = (op (op (op c910 c911) c910) (op c901 (op c910 c901))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 (op x0 x2))) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 (op x0 x2))) x0) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
    have s4_8 : (op (op (op c910 c911) c910) (op c900 (op c910 c900))) = (op (op (op c910 c911) c910) (op c901 (op c910 c901))) := (hyp : (op (op (op c910 c911) c910) (op c900 (op c910 c900))) = (op (op (op c910 c911) c910) (op c901 (op c910 c901))))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x0) h) x0) x0)) (s4_6 x2 x0).symm) : (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (op (op (op (op (op x0 x1) x0) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) x0) x0)).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op (op (op (op x0 x1) x0) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) x0) x0) = (i1 x2 x0)))
    have s4_20 : c900 = c901 := ((((((s4_7 c900 c910).symm : c900 = (i1 (op c900 (op c910 c900)) c910)).trans ((s4_12 c910 c911 (op c900 (op c910 c900))).symm : (i1 (op c900 (op c910 c900)) c910) = (op (op (op (op (op c910 c911) c910) (op c900 (op c910 c900))) c910) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s4_8) : (op (op (op (op (op c910 c911) c910) (op c900 (op c910 c900))) c910) c910) = (op (op (op (op (op c910 c911) c910) (op c901 (op c910 c901))) c910) c910))).trans ((s4_12 c910 c911 (op c901 (op c910 c901))) : (op (op (op (op (op c910 c911) c910) (op c901 (op c910 c901))) c910) c910) = (i1 (op c901 (op c910 c901)) c910))).trans ((s4_7 c901 c910) : (i1 (op c901 (op c910 c901)) c910) = c901))
    exact (s4_20 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (op (i2 x3 x1 x2) (op x1 (i2 x3 x1 x2)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) (op x0 (op x1 x0)))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) (op x0 (op x1 x0)))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x1 x2) x1) (op x0 (op x1 x0))) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op (op x1 x2) x1) (op x0 (op x1 x0))) x1 x2) x0 (e4 x1 x2 (op (op (op x1 x2) x1) (op x0 (op x1 x0))))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 (op x0 x2))) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 (op x0 x2))) x0) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x0 x1) x0) (op x2 (op x0 x2))) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op (op x0 x1) x0) (op x2 (op x0 x2))) x0 x1) = x2)
  have e13 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (op (i2 x3 x0 x1) (op x0 (i2 x3 x0 x1)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op h (op x0 h))), (e10 x0 x1 h)⟩) (op (op (op x0 x1) x0) (op (i2 x3 x0 x1) (op x0 (i2 x3 x0 x1)))) x3 (e10 x0 x1 (i2 x3 x0 x1))
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) (op x0 (op x1 x0))) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) (op x0 (op x1 x0))), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x2 (op x0 x2))) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e14 x2 x0 x1).symm : (op (op (op x0 x1) x0) (op x2 (op x0 x2))) = (d1 x2 x0 x1))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e14 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (op x1 x2) x1) (op (i2 x0 x1 x2) (op x1 (i2 x0 x1 x2))))).trans ((e13 x1 x2 x0) : (op (op (op x1 x2) x1) (op (i2 x0 x1 x2) (op x1 (i2 x0 x1 x2)))) = x0))
  have e27 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 (i1 x2 x0) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e7 x2 x0).symm) : (op (op (op x0 x1) x0) x2) = (op (op (op x0 x1) x0) (op (i1 x2 x0) (op x0 (i1 x2 x0))))).trans ((e15 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) x0) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) = (d1 (i1 x2 x0) x0 x1)))
  have e77 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d1 h x1 x2) x1) x1)) (e8 x0 x1).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (d1 (i1 (op x0 (op x1 x0)) x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e27 x1 x2 (op x0 (op x1 x0))).symm) : (op (op (d1 (i1 (op x0 (op x1 x0)) x1) x1 x2) x1) x1) = (op (op (op (op (op x1 x2) x1) (op x0 (op x1 x0))) x1) x1))).trans ((e6 x1 x2 x0) : (op (op (op (op (op x1 x2) x1) (op x0 (op x1 x0))) x1) x1) = x0))
  have e78 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e77 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e77 (op x3 x1) x1 x2)
  obtain ⟨d4, e79⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e80 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d4 x0 x1) := fun x0 x1 => ((e79 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d4 x0 x1))
  have e81 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e79 x0 x1)) : (op (d4 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e77 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e82 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e79 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e78 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e83 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e78 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e84 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e77 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e77 (op (op x3 x1) x1) x1 x2)
  have e85 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e84 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e87 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e77 (i2 x0 x1 x2) x1 x2).symm : (i2 x0 x1 x2) = (op (op (d1 (i2 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e17 x0 x1 x2)) : (op (op (d1 (i2 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e111 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d4 x0 x1) := fun x0 x1 x2 => (((e82 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d4 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e83 x0 x1 x2)) : (d4 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d4 x0 x1)))
  have e115 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0 x0) x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e27 x0 x1 x0).symm) : (d1 (d1 (i1 x0 x0) x0 x1) x0 x2) = (d1 (op (op (op x0 x1) x0) x0) x0 x2)).trans ((e85 (op x0 x1) x0 x2) : (d1 (op (op (op x0 x1) x0) x0) x0 x2) = (op x0 x1)))
  have e118 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e77 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e85 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e119 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e85 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (d1 x0 x1 x0) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e80 x0 x1)) : (d1 (op (op (d1 x0 x1 x0) x1) x1) x1 x2) = (d1 (op (d4 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e81 x0 x1)) : (d1 (op (d4 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e222 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e115 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 (i1 x0 x0) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e118 (i1 x0 x0) x0 x2 x1).symm) : (d1 (d1 (i1 x0 x0) x0 x1) x0 x0) = (d1 (d1 (i1 x0 x0) x0 x2) x0 x0))).trans ((e115 x0 x2 x0) : (d1 (d1 (i1 x0 x0) x0 x2) x0 x0) = (op x0 x2)))
  have e223 : ∀ (x0 x1 : M), (op x0 x1) = (op x0 (i1 x0 x0)) := fun x0 x1 => ((((e115 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 (i1 x0 x0) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e119 (i1 x0 x0) x0 x1).symm) : (d1 (d1 (i1 x0 x0) x0 x1) x0 x0) = (d1 (d1 (i1 x0 x0) x0 (i1 x0 x0)) x0 x0))).trans ((e115 x0 (i1 x0 x0) x0) : (d1 (d1 (i1 x0 x0) x0 (i1 x0 x0)) x0 x0) = (op x0 (i1 x0 x0))))
  have e230 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2)) (e222 x0 (op x2 x0) x1).symm) : (i1 (op x0 x1) x2) = (i1 (op x0 (op x2 x0)) x2)).trans ((e8 x0 x2) : (i1 (op x0 (op x2 x0)) x2) = x0))
  have e240 : ∀ (x0 x1 x2 : M), (d4 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x2)) (e222 x0 x2 x1).symm) : (d4 (op x0 x1) x2) = (d4 (op x0 x2) x2)).trans ((e82 x0 x2) : (d4 (op x0 x2) x2) = x0))
  have e242 : ∀ (x0 x1 x2 x3 : M), (i2 x0 x1 x2) = (op (op x0 x1) x3) := fun x0 x1 x2 x3 => (((e87 x0 x1 x2) : (i2 x0 x1 x2) = (op (op x0 x1) x1)).trans ((e222 (op x0 x1) x1 x3) : (op (op x0 x1) x1) = (op (op x0 x1) x3)))
  have e243 : ∀ (x0 x1 x2 x3 : M), (i2 x0 x1 x2) = (op (op x0 x3) x1) := fun x0 x1 x2 x3 => (((e87 x0 x1 x2) : (i2 x0 x1 x2) = (op (op x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e222 x0 x1 x3)) : (op (op x0 x1) x1) = (op (op x0 x3) x1)))
  have e245 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 x1) x2 x3) = (d4 x0 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x2 x3)) (e222 x0 x2 x1).symm) : (d1 (op x0 x1) x2 x3) = (d1 (op x0 x2) x2 x3)).trans ((e111 x0 x2 x3) : (d1 (op x0 x2) x2 x3) = (d4 x0 x2)))
  have e252 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 (op x2 x0)) := fun x0 x1 x2 => ((((e7 (op x0 x1) x2).symm : (op x0 x1) = (op (i1 (op x0 x1) x2) (op x2 (i1 (op x0 x1) x2)))).trans ((congrArg (fun (h : M) => (op h (op x2 (i1 (op x0 x1) x2)))) (e230 x0 x1 x2)) : (op (i1 (op x0 x1) x2) (op x2 (i1 (op x0 x1) x2))) = (op x0 (op x2 (i1 (op x0 x1) x2))))).trans ((congrArg (fun (h : M) => (op x0 (op x2 h))) (e230 x0 x1 x2)) : (op x0 (op x2 (i1 (op x0 x1) x2))) = (op x0 (op x2 x0))))
  have e258 : ∀ (x0 x1 x2 x3 : M), (i1 (i2 x0 x1 x2) x3) = (op x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x3)) (e87 x0 x1 x2)) : (i1 (i2 x0 x1 x2) x3) = (i1 (op (op x0 x1) x1) x3)).trans ((e230 (op x0 x1) x1 x3) : (i1 (op (op x0 x1) x1) x3) = (op x0 x1)))
  have e404 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (op x0 (op x2 x3)) := fun x0 x1 x2 x3 => (((e252 x0 x1 x2) : (op x0 x1) = (op x0 (op x2 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e222 x2 x0 x3)) : (op x0 (op x2 x0)) = (op x0 (op x2 x3))))
  have e543 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i2 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((((congrArg (fun (h : M) => (d1 h x3 x4)) (e242 x0 x1 x2 x3)) : (d1 (i2 x0 x1 x2) x3 x4) = (d1 (op (op x0 x1) x3) x3 x4)).trans ((e111 (op x0 x1) x3 x4) : (d1 (op (op x0 x1) x3) x3 x4) = (d4 (op x0 x1) x3))).trans ((e240 x0 x1 x3) : (d4 (op x0 x1) x3) = x0))
  have e550 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op (op x0 x1) x0) := fun x0 x1 x2 => ((((e242 x0 x1 x2 x0) : (i2 x0 x1 x2) = (op (op x0 x1) x0)).trans ((e223 (op x0 x1) x0) : (op (op x0 x1) x0) = (op (op x0 x1) (i1 (op x0 x1) (op x0 x1))))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e230 x0 x1 (op x0 x1))) : (op (op x0 x1) (i1 (op x0 x1) (op x0 x1))) = (op (op x0 x1) x0)))
  have e1324 : ∀ (x0 x1 x2 x3 : M), (i2 x0 x0 x1) = (i2 x0 x2 x3) := fun x0 x1 x2 x3 => (((e243 x0 x0 x1 x2) : (i2 x0 x0 x1) = (op (op x0 x2) x0)).trans ((e550 x0 x2 x3).symm : (op (op x0 x2) x0) = (i2 x0 x2 x3)))
  have e1377 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e258 x0 x0 x0 x0).symm : (op x0 x0) = (i1 (i2 x0 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e1324 x0 x0 x1 x0)) : (i1 (i2 x0 x0 x0) x0) = (i1 (i2 x0 x1 x0) x0))).trans ((e258 x0 x1 x0 x0) : (i1 (i2 x0 x1 x0) x0) = (op x0 x1)))
  have e1384 : ∀ (x0 x1 x2 : M), (op x0 x0) = (op x0 (op x1 x2)) := fun x0 x1 x2 => (((e1377 x0 x0) : (op x0 x0) = (op x0 x0)).trans ((e404 x0 x0 x1 x2) : (op x0 x0) = (op x0 (op x1 x2))))
  have e1448 : ∀ (x0 x1 x2 : M), (d4 x0 x0) = (d1 x1 x0 x2) := fun x0 x1 x2 => (((((((e245 x0 x2 x0 x2).symm : (d4 x0 x0) = (d1 (op x0 x2) x0 x2)).trans ((congrArg (fun (h : M) => (d1 h x0 x2)) (e230 (op x0 x2) x0 x0).symm) : (d1 (op x0 x2) x0 x2) = (d1 (i1 (op (op x0 x2) x0) x0) x0 x2))).trans ((e27 x0 x2 (op (op x0 x2) x0)).symm : (d1 (i1 (op (op x0 x2) x0) x0) x0 x2) = (op (op (op x0 x2) x0) (op (op x0 x2) x0)))).trans ((e1384 (op (op x0 x2) x0) x1 x0) : (op (op (op x0 x2) x0) (op (op x0 x2) x0)) = (op (op (op x0 x2) x0) (op x1 x0)))).trans ((e27 x0 x2 (op x1 x0)) : (op (op (op x0 x2) x0) (op x1 x0)) = (d1 (i1 (op x1 x0) x0) x0 x2))).trans ((congrArg (fun (h : M) => (d1 h x0 x2)) (e230 x1 x0 x0)) : (d1 (i1 (op x1 x0) x0) x0 x2) = (d1 x1 x0 x2)))
  have e1490 : ∀ (x0 x1 : M), (d4 x0 x0) = x1 := fun x0 x1 => (((e1448 x0 (i2 x1 x0 x0) x0) : (d4 x0 x0) = (d1 (i2 x1 x0 x0) x0 x0)).trans ((e543 x1 x0 x0 x0 x0) : (d1 (i2 x1 x0 x0) x0 x0) = x1))
  intro ua ub
  exact (e1490 ua ua).symm.trans (e1490 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 (op x1 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

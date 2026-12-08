import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 (op x0 x1))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 (op x0 x1))) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 (op x2 x0))) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 (op x2 x0))) x0) x0) = x2)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c910) (op c900 (op c900 c910))) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) c910) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) c910) (op c900 (op c900 c910))) c910) c910) = (op (op (op (op (op c910 c900) c910) (op c901 (op c901 c910))) c910) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 c900) c910) (op c901 (op c901 c910))) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) (op c900 (op c900 c910))) = (op (op (op c910 c911) c910) (op c901 (op c901 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 (op x2 x0))) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 (op x2 x0))) x0) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
    have s4_8 : (op (op (op c910 c911) c910) (op c900 (op c900 c910))) = (op (op (op c910 c911) c910) (op c901 (op c901 c910))) := (hyp : (op (op (op c910 c911) c910) (op c900 (op c900 c910))) = (op (op (op c910 c911) c910) (op c901 (op c901 c910))))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x0) h) x0) x0)) (s4_6 x2 x0).symm) : (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (op (op (op (op (op x0 x1) x0) (op (i1 x2 x0) (op (i1 x2 x0) x0))) x0) x0)).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op (op (op (op x0 x1) x0) (op (i1 x2 x0) (op (i1 x2 x0) x0))) x0) x0) = (i1 x2 x0)))
    have s4_19 : c900 = c901 := ((((((s4_7 c900 c910).symm : c900 = (i1 (op c900 (op c900 c910)) c910)).trans ((s4_12 c910 c911 (op c900 (op c900 c910))).symm : (i1 (op c900 (op c900 c910)) c910) = (op (op (op (op (op c910 c911) c910) (op c900 (op c900 c910))) c910) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s4_8) : (op (op (op (op (op c910 c911) c910) (op c900 (op c900 c910))) c910) c910) = (op (op (op (op (op c910 c911) c910) (op c901 (op c901 c910))) c910) c910))).trans ((s4_12 c910 c911 (op c901 (op c901 c910))) : (op (op (op (op (op c910 c911) c910) (op c901 (op c901 c910))) c910) c910) = (i1 (op c901 (op c901 c910)) c910))).trans ((s4_7 c901 c910) : (i1 (op c901 (op c901 c910)) c910) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (op (i2 x3 x1 x2) (op (i2 x3 x1 x2) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) (op x0 (op x0 x1)))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) (op x0 (op x0 x1)))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x1 x2) x1) (op x0 (op x0 x1))) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op (op x1 x2) x1) (op x0 (op x0 x1))) x1 x2) x0 (e4 x1 x2 (op (op (op x1 x2) x1) (op x0 (op x0 x1))))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 (op x2 x0))) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 (op x2 x0))) x0) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x0 x1) x0) (op x2 (op x2 x0))) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op (op x0 x1) x0) (op x2 (op x2 x0))) x0 x1) = x2)
  have e13 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (op (i2 x3 x0 x1) (op (i2 x3 x0 x1) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op h (op h x0))), (e10 x0 x1 h)⟩) (op (op (op x0 x1) x0) (op (i2 x3 x0 x1) (op (i2 x3 x0 x1) x0))) x3 (e10 x0 x1 (i2 x3 x0 x1))
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) (op x0 (op x0 x1))) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) (op x0 (op x0 x1))), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x2 (op x2 x0))) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e14 x2 x0 x1).symm : (op (op (op x0 x1) x0) (op x2 (op x2 x0))) = (d1 x2 x0 x1))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e14 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (op x1 x2) x1) (op (i2 x0 x1 x2) (op (i2 x0 x1 x2) x1)))).trans ((e13 x1 x2 x0) : (op (op (op x1 x2) x1) (op (i2 x0 x1 x2) (op (i2 x0 x1 x2) x1))) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 (i1 x2 x0) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e7 x2 x0).symm) : (op (op (op x0 x1) x0) x2) = (op (op (op x0 x1) x0) (op (i1 x2 x0) (op (i1 x2 x0) x0)))).trans ((e15 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) x0) (op (i1 x2 x0) (op (i1 x2 x0) x0))) = (d1 (i1 x2 x0) x0 x1)))
  have e41 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d1 h x1 x2) x1) x1)) (e8 x0 x1).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (d1 (i1 (op x0 (op x0 x1)) x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e28 x1 x2 (op x0 (op x0 x1))).symm) : (op (op (d1 (i1 (op x0 (op x0 x1)) x1) x1 x2) x1) x1) = (op (op (op (op (op x1 x2) x1) (op x0 (op x0 x1))) x1) x1))).trans ((e6 x1 x2 x0) : (op (op (op (op (op x1 x2) x1) (op x0 (op x0 x1))) x1) x1) = x0))
  have e42 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e41 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e41 (op x3 x1) x1 x2)
  obtain ⟨d2, e43⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 x0 x1) := fun x0 x1 => ((e43 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d2 x0 x1))
  have e45 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e43 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e41 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e46 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e43 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e42 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e47 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e42 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e48 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e41 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e41 (op (op x3 x1) x1) x1 x2)
  have e49 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e48 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e51 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e41 (i2 x0 x1 x2) x1 x2).symm : (i2 x0 x1 x2) = (op (op (d1 (i2 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e17 x0 x1 x2)) : (op (op (d1 (i2 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e54 : ∀ (x0 x1 : M), (i1 (op (d2 x0 x1) x0) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (d2 x0 x1) h) x1)) (e45 x0 x1).symm) : (i1 (op (d2 x0 x1) x0) x1) = (i1 (op (d2 x0 x1) (op (d2 x0 x1) x1)) x1)).trans ((e8 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) (op (d2 x0 x1) x1)) x1) = (d2 x0 x1)))
  have e69 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e46 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d2 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e47 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d2 x0 x1)))
  have e73 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0 x0) x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e28 x0 x1 x0).symm) : (d1 (d1 (i1 x0 x0) x0 x1) x0 x2) = (d1 (op (op (op x0 x1) x0) x0) x0 x2)).trans ((e49 (op x0 x1) x0 x2) : (d1 (op (op (op x0 x1) x0) x0) x0 x2) = (op x0 x1)))
  have e75 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e41 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e49 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e76 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e49 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (d1 x0 x1 x0) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e44 x0 x1)) : (d1 (op (op (d1 x0 x1 x0) x1) x1) x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e45 x0 x1)) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e105 : ∀ (x0 : M), (i1 x0 x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e45 x0 x0).symm) : (i1 x0 x0) = (i1 (op (d2 x0 x0) x0) x0)).trans ((e54 x0 x0) : (i1 (op (d2 x0 x0) x0) x0) = (d2 x0 x0)))
  have e109 : ∀ (x0 x1 x2 : M), (d1 (d1 (d2 x0 x0) x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d1 h x0 x1) x0 x2)) (e105 x0).symm) : (d1 (d1 (d2 x0 x0) x0 x1) x0 x2) = (d1 (d1 (i1 x0 x0) x0 x1) x0 x2)).trans ((e73 x0 x1 x2) : (d1 (d1 (i1 x0 x0) x0 x1) x0 x2) = (op x0 x1)))
  have e110 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e109 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 (d2 x0 x0) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e75 (d2 x0 x0) x0 x2 x1).symm) : (d1 (d1 (d2 x0 x0) x0 x1) x0 x0) = (d1 (d1 (d2 x0 x0) x0 x2) x0 x0))).trans ((e109 x0 x2 x0) : (d1 (d1 (d2 x0 x0) x0 x2) x0 x0) = (op x0 x2)))
  have e111 : ∀ (x0 x1 : M), (op x0 x1) = (op x0 (d2 x0 x0)) := fun x0 x1 => ((((e109 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 (d2 x0 x0) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e76 (d2 x0 x0) x0 x1).symm) : (d1 (d1 (d2 x0 x0) x0 x1) x0 x0) = (d1 (d1 (d2 x0 x0) x0 (d2 x0 x0)) x0 x0))).trans ((e109 x0 (d2 x0 x0) x0) : (d1 (d1 (d2 x0 x0) x0 (d2 x0 x0)) x0 x0) = (op x0 (d2 x0 x0))))
  have e117 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2)) (e110 x0 (op x0 x2) x1).symm) : (i1 (op x0 x1) x2) = (i1 (op x0 (op x0 x2)) x2)).trans ((e8 x0 x2) : (i1 (op x0 (op x0 x2)) x2) = x0))
  have e119 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e110 (i1 x0 x1) (op (i1 x0 x1) x1) x2).symm : (op (i1 x0 x1) x2) = (op (i1 x0 x1) (op (i1 x0 x1) x1))).trans ((e7 x0 x1) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0))
  have e126 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e110 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e45 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e127 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e110 x0 x2 x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 x2) x2)).trans ((e46 x0 x2) : (d2 (op x0 x2) x2) = x0))
  have e128 : ∀ (x0 x1 x2 x3 : M), (i2 x0 x1 x2) = (op (op x0 x1) x3) := fun x0 x1 x2 x3 => (((e51 x0 x1 x2) : (i2 x0 x1 x2) = (op (op x0 x1) x1)).trans ((e110 (op x0 x1) x1 x3) : (op (op x0 x1) x1) = (op (op x0 x1) x3)))
  have e129 : ∀ (x0 x1 x2 x3 : M), (i2 x0 x1 x2) = (op (op x0 x3) x1) := fun x0 x1 x2 x3 => (((e51 x0 x1 x2) : (i2 x0 x1 x2) = (op (op x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e110 x0 x1 x3)) : (op (op x0 x1) x1) = (op (op x0 x3) x1)))
  have e131 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 x1) x2 x3) = (d2 x0 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x2 x3)) (e110 x0 x2 x1).symm) : (d1 (op x0 x1) x2 x3) = (d1 (op x0 x2) x2 x3)).trans ((e69 x0 x2 x3) : (d1 (op x0 x2) x2 x3) = (d2 x0 x2)))
  have e139 : ∀ (x0 x1 x2 x3 : M), (i1 (i2 x0 x1 x2) x3) = (op x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x3)) (e51 x0 x1 x2)) : (i1 (i2 x0 x1 x2) x3) = (i1 (op (op x0 x1) x1) x3)).trans ((e117 (op x0 x1) x1 x3) : (i1 (op (op x0 x1) x1) x3) = (op x0 x1)))
  have e151 : ∀ (x0 x1 x2 x3 : M), (i2 (d2 x0 x1) x2 x3) = (op x0 x2) := fun x0 x1 x2 x3 => (((e51 (d2 x0 x1) x2 x3) : (i2 (d2 x0 x1) x2 x3) = (op (op (d2 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e126 x0 x1 x2)) : (op (op (d2 x0 x1) x2) x2) = (op x0 x2)))
  have e216 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i2 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((((congrArg (fun (h : M) => (d1 h x3 x4)) (e128 x0 x1 x2 x3)) : (d1 (i2 x0 x1 x2) x3 x4) = (d1 (op (op x0 x1) x3) x3 x4)).trans ((e69 (op x0 x1) x3 x4) : (d1 (op (op x0 x1) x3) x3 x4) = (d2 (op x0 x1) x3))).trans ((e127 x0 x1 x3) : (d2 (op x0 x1) x3) = x0))
  have e220 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op (op x0 x1) x0) := fun x0 x1 x2 => ((((e128 x0 x1 x2 x0) : (i2 x0 x1 x2) = (op (op x0 x1) x0)).trans ((e111 (op x0 x1) x0) : (op (op x0 x1) x0) = (op (op x0 x1) (d2 (op x0 x1) (op x0 x1))))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e127 x0 x1 (op x0 x1))) : (op (op x0 x1) (d2 (op x0 x1) (op x0 x1))) = (op (op x0 x1) x0)))
  have e231 : ∀ (x1 x2 x3 x4 x5 : M), (i2 (d1 x5 x3 x4) x1 x2) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x3 x4)) (fun (h : M) => ⟨(i2 h x1 x2), (e216 h x1 x2 x3 x4)⟩) (i2 (d1 x5 x3 x4) x1 x2) x5 (e216 (d1 x5 x3 x4) x1 x2 x3 x4)
  have e232 : ∀ (x0 x1 x2 x3 x4 : M), (i2 (d1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((e231 x3 x4 x1 x2 x0) : (i2 (d1 x0 x1 x2) x3 x4) = x0)
  have e462 : ∀ (x0 x1 x2 x3 : M), (i2 x0 x0 x1) = (i2 x0 x2 x3) := fun x0 x1 x2 x3 => (((e129 x0 x0 x1 x2) : (i2 x0 x0 x1) = (op (op x0 x2) x0)).trans ((e220 x0 x2 x3).symm : (op (op x0 x2) x0) = (i2 x0 x2 x3)))
  have e473 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e139 x0 x0 x0 x0).symm : (op x0 x0) = (i1 (i2 x0 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e462 x0 x0 x1 x0)) : (i1 (i2 x0 x0 x0) x0) = (i1 (i2 x0 x1 x0) x0))).trans ((e139 x0 x1 x0 x0) : (i1 (i2 x0 x1 x0) x0) = (op x0 x1)))
  have e474 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x1 x2) = (d2 x1 x1) := fun x0 x1 x2 => ((((((e28 x1 x2 x0).symm : (d1 (i1 x0 x1) x1 x2) = (op (op (op x1 x2) x1) x0)).trans ((e473 (op (op x1 x2) x1) x0).symm : (op (op (op x1 x2) x1) x0) = (op (op (op x1 x2) x1) (op (op x1 x2) x1)))).trans ((e28 x1 x2 (op (op x1 x2) x1)) : (op (op (op x1 x2) x1) (op (op x1 x2) x1)) = (d1 (i1 (op (op x1 x2) x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e117 (op x1 x2) x1 x1)) : (d1 (i1 (op (op x1 x2) x1) x1) x1 x2) = (d1 (op x1 x2) x1 x2))).trans ((e131 x1 x2 x1 x2) : (d1 (op x1 x2) x1 x2) = (d2 x1 x1)))
  have e895 : ∀ (x0 x1 x2 : M), (op x0 x1) = (i1 x2 x0) := fun x0 x1 x2 => ((((e151 x0 x0 x1 x0).symm : (op x0 x1) = (i2 (d2 x0 x0) x1 x0)).trans ((congrArg (fun (h : M) => (i2 h x1 x0)) (e474 x2 x0 x0).symm) : (i2 (d2 x0 x0) x1 x0) = (i2 (d1 (i1 x2 x0) x0 x0) x1 x0))).trans ((e232 (i1 x2 x0) x0 x0 x1 x0) : (i2 (d1 (i1 x2 x0) x0 x0) x1 x0) = (i1 x2 x0)))
  have e918 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => (((((e474 x0 x0 x0).symm : (d2 x0 x0) = (d1 (i1 x0 x0) x0 x0)).trans ((e28 x0 x0 x0).symm : (d1 (i1 x0 x0) x0 x0) = (op (op (op x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e895 (op x0 x0) x0 x1)) : (op (op (op x0 x0) x0) x0) = (op (i1 x1 (op x0 x0)) x0))).trans ((e119 x1 (op x0 x0) x0) : (op (i1 x1 (op x0 x0)) x0) = x1))
  intro ua ub
  exact (e918 ua ua).symm.trans (e918 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 (op x0 x1))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

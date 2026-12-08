import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x2) x0)) (op x1 (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x2) x0)) (op x1 (op x1 x1)))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x2) x1)) (op x0 (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x2) x1)) (op x0 (op x0 x0)))) = x1)
    have s2_4 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h x1)) (op x0 (op x0 x0))))) (s2_3 x0 x2 x0).symm) : (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0)))) = (op x0 (op (op x1 (op (op x0 (op (op x2 (op (op x0 x0) x2)) (op x0 (op x0 x0)))) x1)) (op x0 (op x0 x0))))).trans ((s2_3 x0 x1 (op (op x2 (op (op x0 x0) x2)) (op x0 (op x0 x0)))) : (op x0 (op (op x1 (op (op x0 (op (op x2 (op (op x0 x0) x2)) (op x0 (op x0 x0)))) x1)) (op x0 (op x0 x0)))) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c900 c900 c900).symm : c900 = (op c900 (op (op c900 (op c900 c900)) (op c900 (op c900 c900))))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 (op c900 c900))))) s2_4) : (op c900 (op (op c900 (op c900 c900)) (op c900 (op c900 c900)))) = (op c900 (op (op c901 (op c901 c901)) (op c900 (op c900 c900)))))).trans ((s2_7 c900 c901 c901) : (op c900 (op (op c901 (op c901 c901)) (op c900 (op c900 c900)))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 (op x0 x0))) = x0 := fun x0 => j2 (i1 (op x0 (op x0 x0))) x0 (e2 (op x0 (op x0 x0)))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c910 c911) c900)) = (op c901 (op (op c910 c911) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x2) x1)) (op x0 (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x2) x1)) (op x0 (op x0 x0)))) = x1)
    have s4_8 : (op c900 (op (op c910 c911) c900)) = (op c901 (op (op c910 c911) c901)) := (hyp : (op c900 (op (op c910 c911) c900)) = (op c901 (op (op c910 c911) c901)))
    have s4_11 : c900 = c901 := ((((s4_5 c910 c900 c911).symm : c900 = (op c910 (op (op c900 (op (op c910 c911) c900)) (op c910 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 (op c910 c910))))) s4_8) : (op c910 (op (op c900 (op (op c910 c911) c900)) (op c910 (op c910 c910)))) = (op c910 (op (op c901 (op (op c910 c911) c901)) (op c910 (op c910 c910)))))).trans ((s4_5 c910 c901 c911) : (op c910 (op (op c901 (op (op c910 c911) c901)) (op c910 (op c910 c910)))) = c901))
    exact (s4_11 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i2 x3 x1 x2) (op (op x1 x2) (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 x2) x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 x2) x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op (op x1 x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op x0 (op (op x1 x2) x0)) x1 x2) x0 (e4 x1 x2 (op x0 (op (op x1 x2) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x2) x1)) (op x0 (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x2) x1)) (op x0 (op x0 x0)))) = x1)
  have e8 : ∀ (x0 : M), (i1 (op x0 (op x0 x0))) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 (op x0 x0))) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op (op x1 x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op x0 (op (op x1 x2) x0)) x1 x2) = x0)
  have e11 : ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(op h (op h h)), (e8 h)⟩) (op (i1 x1) (op (i1 x1) (i1 x1))) x1 (e8 (i1 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e12 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e14 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e12 x0)) : (i1 (d1 x0)) = (i1 (op x0 (op x0 x0)))).trans ((e8 x0) : (i1 (op x0 (op x0 x0))) = x0))
  have e15 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => (((e12 (i1 x0)) : (d1 (i1 x0)) = (op (i1 x0) (op (i1 x0) (i1 x0)))).trans ((e11 x0) : (op (i1 x0) (op (i1 x0) (i1 x0))) = x0))
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op x0 (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e20 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e19 x0 x1 x2).symm : (op x0 (op (op x1 x2) x0)) = (d2 x0 x1 x2))
  have e21 : ∀ (x0 x1 x2 : M), (i2 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 x2)) (e19 x0 x1 x2)) : (i2 (d2 x0 x1 x2) x1 x2) = (i2 (op x0 (op (op x1 x2) x0)) x1 x2)).trans ((e10 x0 x1 x2) : (i2 (op x0 (op (op x1 x2) x0)) x1 x2) = x0))
  have e23 : ∀ (x0 x1 : M), (i2 (d1 (op x0 x1)) x0 x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x0 x1)) (e13 (op x0 x1)).symm) : (i2 (d1 (op x0 x1)) x0 x1) = (i2 (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0 x1)).trans ((e10 (op x0 x1) x0 x1) : (i2 (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0 x1) = (op x0 x1)))
  have e25 : ∀ (x0 x1 : M), (i2 (op x0 (op (d1 x1) x0)) x1 (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 (op h x0)) x1 (op x1 x1))) (e13 x1).symm) : (i2 (op x0 (op (d1 x1) x0)) x1 (op x1 x1)) = (i2 (op x0 (op (op x1 (op x1 x1)) x0)) x1 (op x1 x1))).trans ((e10 x0 x1 (op x1 x1)) : (i2 (op x0 (op (op x1 (op x1 x1)) x0)) x1 (op x1 x1)) = x0))
  have e28 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0 x1) = (d1 (op x0 x1)) := fun x0 x1 => (((e20 (op x0 x1) x0 x1).symm : (d2 (op x0 x1) x0 x1) = (op (op x0 x1) (op (op x0 x1) (op x0 x1)))).trans ((e13 (op x0 x1)) : (op (op x0 x1) (op (op x0 x1) (op x0 x1))) = (d1 (op x0 x1))))
  have e33 : ∀ (x0 : M), (i2 (d1 (d1 x0)) x0 (op x0 x0)) = (d1 x0) := fun x0 => ((((congrArg (fun (h : M) => (i2 (d1 h) x0 (op x0 x0))) (e13 x0).symm) : (i2 (d1 (d1 x0)) x0 (op x0 x0)) = (i2 (d1 (op x0 (op x0 x0))) x0 (op x0 x0))).trans ((e23 x0 (op x0 x0)) : (i2 (d1 (op x0 (op x0 x0))) x0 (op x0 x0)) = (op x0 (op x0 x0)))).trans ((e13 x0) : (op x0 (op x0 x0)) = (d1 x0)))
  have e37 : ∀ (x0 : M), (i2 (d1 x0) (i1 x0) (op (i1 x0) (i1 x0))) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i2 (d1 h) (i1 x0) (op (i1 x0) (i1 x0)))) (e15 x0).symm) : (i2 (d1 x0) (i1 x0) (op (i1 x0) (i1 x0))) = (i2 (d1 (d1 (i1 x0))) (i1 x0) (op (i1 x0) (i1 x0)))).trans ((e33 (i1 x0)) : (i2 (d1 (d1 (i1 x0))) (i1 x0) (op (i1 x0) (i1 x0))) = (d1 (i1 x0)))).trans ((e15 x0) : (d1 (i1 x0)) = x0))
  have e40 : ∀ (x1 x2 : M), (op (i2 x2 x1 (op x1 x1)) (op (d1 x1) (i2 x2 x1 (op x1 x1)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i2 h x1 (op x1 x1))) (fun (h : M) => ⟨(op h (op (d1 x1) h)), (e25 h x1)⟩) (op (i2 x2 x1 (op x1 x1)) (op (d1 x1) (i2 x2 x1 (op x1 x1)))) x2 (e25 (i2 x2 x1 (op x1 x1)) x1)
  obtain ⟨d3, e41⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (d1 x1) x0)) := ⟨fun x0 x1 => (op x0 (op (d1 x1) x0)), fun x0 x1 => rfl⟩
  have e42 : ∀ (x0 x1 : M), (op x0 (op (d1 x1) x0)) = (d3 x0 x1) := fun x0 x1 => ((e41 x0 x1).symm : (op x0 (op (d1 x1) x0)) = (d3 x0 x1))
  have e44 : ∀ (x0 x1 : M), (d3 (i2 x0 x1 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e41 (i2 x0 x1 (op x1 x1)) x1) : (d3 (i2 x0 x1 (op x1 x1)) x1) = (op (i2 x0 x1 (op x1 x1)) (op (d1 x1) (i2 x0 x1 (op x1 x1))))).trans ((e40 x1 x0) : (op (i2 x0 x1 (op x1 x1)) (op (d1 x1) (i2 x0 x1 (op x1 x1)))) = x0))
  obtain ⟨d4, e52⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i2 x0 x1 (op x1 x1)) := ⟨fun x0 x1 => (i2 x0 x1 (op x1 x1)), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e52 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (i2 x0 x1 (op x1 x1)) x1)).trans ((e44 x0 x1) : (d3 (i2 x0 x1 (op x1 x1)) x1) = x0))
  have e57 : ∀ (x0 : M), (d3 x0 (i1 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (i1 x0))) (e37 x0).symm) : (d3 x0 (i1 x0)) = (d3 (i2 (d1 x0) (i1 x0) (op (i1 x0) (i1 x0))) (i1 x0))).trans ((e44 (d1 x0) (i1 x0)) : (d3 (i2 (d1 x0) (i1 x0) (op (i1 x0) (i1 x0))) (i1 x0)) = (d1 x0)))
  have e60 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d3 x0 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e15 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (d1 (i1 x1)) x0))).trans ((e42 x0 (i1 x1)) : (op x0 (op (d1 (i1 x1)) x0)) = (d3 x0 (i1 x1))))
  have e76 : ∀ (x0 x1 x2 : M), (d3 x0 (i1 (op x1 x2))) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((e60 x0 (op x1 x2)).symm : (d3 x0 (i1 (op x1 x2))) = (op x0 (op (op x1 x2) x0))).trans ((e20 x0 x1 x2) : (op x0 (op (op x1 x2) x0)) = (d2 x0 x1 x2)))
  have e77 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 (i1 (op x1 x2))) x1 x2) = x0 := fun x0 x1 x2 => (((e76 (d4 x0 (i1 (op x1 x2))) x1 x2).symm : (d2 (d4 x0 (i1 (op x1 x2))) x1 x2) = (d3 (d4 x0 (i1 (op x1 x2))) (i1 (op x1 x2)))).trans ((e54 x0 (i1 (op x1 x2))) : (d3 (d4 x0 (i1 (op x1 x2))) (i1 (op x1 x2))) = x0))
  have e82 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 (i1 (d3 x1 (i1 x2)))) x1 (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d4 x0 (i1 h)) x1 (op x2 x1))) (e60 x1 x2).symm) : (d2 (d4 x0 (i1 (d3 x1 (i1 x2)))) x1 (op x2 x1)) = (d2 (d4 x0 (i1 (op x1 (op x2 x1)))) x1 (op x2 x1))).trans ((e77 x0 x1 (op x2 x1)) : (d2 (d4 x0 (i1 (op x1 (op x2 x1)))) x1 (op x2 x1)) = x0))
  obtain ⟨d5, e99⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (d4 x0 (i1 (d3 x1 (i1 x2)))) := ⟨fun x0 x1 x2 => (d4 x0 (i1 (d3 x1 (i1 x2)))), fun x0 x1 x2 => rfl⟩
  have e100 : ∀ (x0 x1 x2 : M), (d4 x0 (i1 (d3 x1 (i1 x2)))) = (d5 x0 x1 x2) := fun x0 x1 x2 => ((e99 x0 x1 x2).symm : (d4 x0 (i1 (d3 x1 (i1 x2)))) = (d5 x0 x1 x2))
  have e101 : ∀ (x0 x1 x2 : M), (d2 (d5 x0 x1 x2) x1 (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 (op x2 x1))) (e99 x0 x1 x2)) : (d2 (d5 x0 x1 x2) x1 (op x2 x1)) = (d2 (d4 x0 (i1 (d3 x1 (i1 x2)))) x1 (op x2 x1))).trans ((e82 x0 x1 x2) : (d2 (d4 x0 (i1 (d3 x1 (i1 x2)))) x1 (op x2 x1)) = x0))
  have e108 : ∀ (x0 x1 x2 : M), (i2 x0 x1 (op x2 x1)) = (d5 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 (op x2 x1))) (e101 x0 x1 x2).symm) : (i2 x0 x1 (op x2 x1)) = (i2 (d2 (d5 x0 x1 x2) x1 (op x2 x1)) x1 (op x2 x1))).trans ((e21 (d5 x0 x1 x2) x1 (op x2 x1)) : (i2 (d2 (d5 x0 x1 x2) x1 (op x2 x1)) x1 (op x2 x1)) = (d5 x0 x1 x2)))
  have e120 : ∀ (x0 x1 : M), (d5 x0 x1 x1) = (d4 x0 x1) := fun x0 x1 => ((((e100 x0 x1 x1).symm : (d5 x0 x1 x1) = (d4 x0 (i1 (d3 x1 (i1 x1))))).trans ((congrArg (fun (h : M) => (d4 x0 (i1 h))) (e57 x1)) : (d4 x0 (i1 (d3 x1 (i1 x1)))) = (d4 x0 (i1 (d1 x1))))).trans ((congrArg (fun (h : M) => (d4 x0 h)) (e14 x1)) : (d4 x0 (i1 (d1 x1))) = (d4 x0 x1)))
  have e692 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x1 x0 x2) (d1 x0))) = x1 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op x0 (op (d2 x1 x0 x2) h))) (e57 x0).symm) : (op x0 (op (d2 x1 x0 x2) (d1 x0))) = (op x0 (op (d2 x1 x0 x2) (d3 x0 (i1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (d2 x1 x0 x2) h))) (e60 x0 x0).symm) : (op x0 (op (d2 x1 x0 x2) (d3 x0 (i1 x0)))) = (op x0 (op (d2 x1 x0 x2) (op x0 (op x0 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x0 (op x0 x0))))) (e76 x1 x0 x2).symm) : (op x0 (op (d2 x1 x0 x2) (op x0 (op x0 x0)))) = (op x0 (op (d3 x1 (i1 (op x0 x2))) (op x0 (op x0 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x0 (op x0 x0))))) (e60 x1 (op x0 x2)).symm) : (op x0 (op (d3 x1 (i1 (op x0 x2))) (op x0 (op x0 x0)))) = (op x0 (op (op x1 (op (op x0 x2) x1)) (op x0 (op x0 x0)))))).trans ((e6 x0 x1 x2) : (op x0 (op (op x1 (op (op x0 x2) x1)) (op x0 (op x0 x0)))) = x1))
  have e693 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) x0 x2) (d1 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x0 x2) (d1 x0)), (e692 x0 h x2)⟩) (op (d2 (op x0 x3) x0 x2) (d1 x0)) x3 (e692 x0 (op x0 x3) x2)
  have e694 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x0 x2) (d1 x0)) = x1 := fun x0 x1 x2 => ((e693 x0 x2 x1) : (op (d2 (op x0 x1) x0 x2) (d1 x0)) = x1)
  have e695 : ∀ (x0 x2 x3 : M), (d2 (op x0 (op x3 (d1 x0))) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (d1 x0)))) (fun (h : M) => ⟨(d2 h x0 x2), (e692 x0 h x2)⟩) (d2 (op x0 (op x3 (d1 x0))) x0 x2) x3 (e692 x0 (op x0 (op x3 (d1 x0))) x2)
  have e696 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 (d1 x0))) x0 x2) = x1 := fun x0 x1 x2 => ((e695 x0 x2 x1) : (d2 (op x0 (op x1 (d1 x0))) x0 x2) = x1)
  have e733 : ∀ (x0 x1 : M), (op (d1 (op x0 x1)) (d1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x0))) (e28 x0 x1).symm) : (op (d1 (op x0 x1)) (d1 x0)) = (op (d2 (op x0 x1) x0 x1) (d1 x0))).trans ((e694 x0 x1 x1) : (op (d2 (op x0 x1) x0 x1) (d1 x0)) = x1))
  have e784 : ∀ (x0 x2 : M), (op x0 (op (d1 x2) (d1 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (d1 h) (d1 x0))) (fun (h : M) => ⟨(op x0 h), (e733 x0 h)⟩) (op x0 (op (d1 x2) (d1 x0))) x2 (e733 x0 (op (d1 x2) (d1 x0)))
  have e785 : ∀ (x0 x1 : M), (op x0 (op (d1 x1) (d1 x0))) = x1 := fun x0 x1 => ((e784 x0 x1) : (op x0 (op (d1 x1) (d1 x0))) = x1)
  have e786 : ∀ (x0 x1 : M), (op (d1 (op (i1 x0) x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 (op (i1 x0) x1)) h)) (e15 x0).symm) : (op (d1 (op (i1 x0) x1)) x0) = (op (d1 (op (i1 x0) x1)) (d1 (i1 x0)))).trans ((e733 (i1 x0) x1) : (op (d1 (op (i1 x0) x1)) (d1 (i1 x0))) = x1))
  have e845 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (d1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e785 x1 x0).symm) : (d2 x0 x1 x2) = (d2 (op x1 (op (d1 x0) (d1 x1))) x1 x2)).trans ((e696 x1 (d1 x0) x2) : (d2 (op x1 (op (d1 x0) (d1 x1))) x1 x2) = (d1 x0)))
  have e846 : ∀ (x0 x1 x2 : M), (i2 (d1 x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 x2)) (e845 x0 x1 x2).symm) : (i2 (d1 x0) x1 x2) = (i2 (d2 x0 x1 x2) x1 x2)).trans ((e21 x0 x1 x2) : (i2 (d2 x0 x1 x2) x1 x2) = x0))
  have e850 : ∀ (x0 x1 x2 : M), (d5 (d1 x0) x1 x2) = x0 := fun x0 x1 x2 => (((e108 (d1 x0) x1 x2).symm : (d5 (d1 x0) x1 x2) = (i2 (d1 x0) x1 (op x2 x1))).trans ((e846 x0 x1 (op x2 x1)) : (i2 (d1 x0) x1 (op x2 x1)) = x0))
  have e897 : ∀ (x0 x1 : M), (d4 (d1 x0) x1) = x0 := fun x0 x1 => (((e120 (d1 x0) x1).symm : (d4 (d1 x0) x1) = (d5 (d1 x0) x1 x1)).trans ((e850 x0 x1 x1) : (d5 (d1 x0) x1 x1) = x0))
  have e912 : ∀ (x0 x1 : M), (d3 x0 x1) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e897 x0 x1).symm) : (d3 x0 x1) = (d3 (d4 (d1 x0) x1) x1)).trans ((e54 (d1 x0) x1) : (d3 (d4 (d1 x0) x1) x1) = (d1 x0)))
  have e1017 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (op x0 h)) (e786 x0 x1).symm) : (op x0 x1) = (op x0 (op (d1 (op (i1 x0) x1)) x0))).trans ((e60 x0 (d1 (op (i1 x0) x1))) : (op x0 (op (d1 (op (i1 x0) x1)) x0)) = (d3 x0 (i1 (d1 (op (i1 x0) x1)))))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e14 (op (i1 x0) x1))) : (d3 x0 (i1 (d1 (op (i1 x0) x1)))) = (d3 x0 (op (i1 x0) x1)))).trans ((e912 x0 (op (i1 x0) x1)) : (d3 x0 (op (i1 x0) x1)) = (d1 x0)))
  have e1019 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0))) = x1 := fun x0 x1 => ((((e1017 (d1 (d1 x0)) (d1 x0)).symm : (d1 (d1 (d1 x0))) = (op (d1 (d1 x0)) (d1 x0))).trans ((congrArg (fun (h : M) => (op (d1 h) (d1 x0))) (e1017 x0 x1).symm) : (op (d1 (d1 x0)) (d1 x0)) = (op (d1 (op x0 x1)) (d1 x0)))).trans ((e733 x0 x1) : (op (d1 (op x0 x1)) (d1 x0)) = x1))
  intro ua ub
  exact (e1019 ua ua).symm.trans (e1019 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x2) x0)) (op x1 (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

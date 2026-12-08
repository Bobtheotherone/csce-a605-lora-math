import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x2 x0) x0) (op x2 x1))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x2 x0) x0) (op x2 x1))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x2) x2) (op x1 x0))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op x1 x2) x2) (op x1 x0))) x0) = x2)
    have s2_4 : (op (op c910 c900) c900) = (op (op c910 c901) c901) := (hyp : (op (op c910 c900) c900) = (op (op c910 c901) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op c900 (op (op (op c910 c900) c900) (op c910 c900))) c900)).trans ((congrArg (fun (h : M) => (op (op c900 (op h (op c910 c900))) c900)) s2_4) : (op (op c900 (op (op (op c910 c900) c900) (op c910 c900))) c900) = (op (op c900 (op (op (op c910 c901) c901) (op c910 c900))) c900))).trans ((s2_3 c900 c910 c901) : (op (op c900 (op (op (op c910 c901) c901) (op c910 c900))) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 x0) x0) x1) x0 (e2 x1 (op (op x1 x0) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op (op c911 c900) c900) (op c911 c910)) = (op (op (op c911 c901) c901) (op c911 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x2) x2) (op x1 x0))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op x1 x2) x2) (op x1 x0))) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
    have s4_8 : (op (op (op c911 c900) c900) (op c911 c910)) = (op (op (op c911 c901) c901) (op c911 c910)) := (hyp : (op (op (op c911 c900) c900) (op c911 c910)) = (op (op (op c911 c901) c901) (op c911 c910)))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x2 x0))) x0) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h (op x2 x0))) x0)) (s4_6 x2 x1).symm) : (op (op x0 (op x1 (op x2 x0))) x0) = (op (op x0 (op (op (op x2 (i1 x1 x2)) (i1 x1 x2)) (op x2 x0))) x0)).trans ((s4_5 x0 x2 (i1 x1 x2)) : (op (op x0 (op (op (op x2 (i1 x1 x2)) (i1 x1 x2)) (op x2 x0))) x0) = (i1 x1 x2)))
    have s4_31 : c900 = c901 := ((((((s4_7 c911 c900).symm : c900 = (i1 (op (op c911 c900) c900) c911)).trans ((s4_11 c910 (op (op c911 c900) c900) c911).symm : (i1 (op (op c911 c900) c900) c911) = (op (op c910 (op (op (op c911 c900) c900) (op c911 c910))) c910))).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s4_8) : (op (op c910 (op (op (op c911 c900) c900) (op c911 c910))) c910) = (op (op c910 (op (op (op c911 c901) c901) (op c911 c910))) c910))).trans ((s4_11 c910 (op (op c911 c901) c901) c911) : (op (op c910 (op (op (op c911 c901) c901) (op c911 c910))) c910) = (i1 (op (op c911 c901) c901) c911))).trans ((s4_7 c911 c901) : (i1 (op (op c911 c901) c901) c911) = c901))
    exact (s4_31 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x2 (i2 x3 x1 x2)) (i2 x3 x1 x2)) (op x2 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x2 x0) x0) (op x2 x1))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x2 x0) x0) (op x2 x1))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x2 x0) x0) (op x2 x1)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op (op x2 x0) x0) (op x2 x1)) x1 x2) x0 (e4 x1 x2 (op (op (op x2 x0) x0) (op x2 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x2) x2) (op x1 x0))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op x1 x2) x2) (op x1 x0))) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x0 x1) x1) (op x0 x2)) x2 x0) = x1 := fun x0 x1 x2 => ((e5 x1 x2 x0) : (i2 (op (op (op x0 x1) x1) (op x0 x2)) x2 x0) = x1)
  have e13 : ∀ (x0 x2 x3 : M), (op (op (op x0 (i2 x3 x2 x0)) (i2 x3 x2 x0)) (op x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i2 h x2 x0)) (fun (h : M) => ⟨(op (op (op x0 h) h) (op x0 x2)), (e10 x0 h x2)⟩) (op (op (op x0 (i2 x3 x2 x0)) (i2 x3 x2 x0)) (op x0 x2)) x3 (e10 x0 (i2 x3 x2 x0) x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x0) x0) (op x1 x2)) := ⟨fun x0 x1 x2 => (op (op (op x1 x0) x0) (op x1 x2)), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op x0 x2)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e14 x1 x0 x2).symm : (op (op (op x0 x1) x1) (op x0 x2)) = (d1 x1 x0 x2))
  have e16 : ∀ (x0 x1 x2 : M), (i2 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x2 x1)) (e14 x0 x1 x2)) : (i2 (d1 x0 x1 x2) x2 x1) = (i2 (op (op (op x1 x0) x0) (op x1 x2)) x2 x1)).trans ((e10 x1 x0 x2) : (i2 (op (op (op x1 x0) x0) (op x1 x2)) x2 x1) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e14 (i2 x0 x1 x2) x2 x1) : (d1 (i2 x0 x1 x2) x2 x1) = (op (op (op x2 (i2 x0 x1 x2)) (i2 x0 x1 x2)) (op x2 x1))).trans ((e13 x2 x1 x0) : (op (op (op x2 (i2 x0 x1 x2)) (i2 x0 x1 x2)) (op x2 x1)) = x0))
  have e20 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x2 x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op h (op x1 x2)) x2 x1)) (e7 x1 x0).symm) : (i2 (op x0 (op x1 x2)) x2 x1) = (i2 (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x2 x1)).trans ((e10 x1 (i1 x0 x1) x2) : (i2 (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x2 x1) = (i1 x0 x1)))
  have e35 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x2 x0)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e15 x2 x1 x0).symm) : (op (op x0 (d1 x1 x2 x0)) x0) = (op (op x0 (op (op (op x2 x1) x1) (op x2 x0))) x0)).trans ((e6 x0 x2 x1) : (op (op x0 (op (op (op x2 x1) x1) (op x2 x0))) x0) = x1))
  have e36 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x2 x0)), (e35 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x2 x0)) x3 (e35 x0 (op x3 x0) x2)
  obtain ⟨d2, e37⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x0 x1)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e37 x1 x0).symm : (op x0 (d1 x1 x1 x0)) = (d2 x1 x0))
  have e39 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e37 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x0 x1)) x1)).trans ((e35 x1 x0 x0) : (op (op x1 (d1 x0 x0 x1)) x1) = x0))
  have e40 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e37 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) (op x0 x1) x1))).trans ((e36 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) (op x0 x1) x1)) = x0))
  have e41 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x2 x0)) = x1 := fun x0 x1 x2 => ((e36 x0 x2 x1) : (op x0 (d1 (op x1 x0) x2 x0)) = x1)
  have e42 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x2 x0), (e35 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x2 x0) x3 (e35 x0 (op (op x0 x3) x0) x2)
  have e43 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x2 x0) = x1 := fun x0 x1 x2 => ((e42 x0 x2 x1) : (d1 (op (op x0 x1) x0) x2 x0) = x1)
  have e45 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op (op x1 x0) x1) := fun x0 x1 x2 => (((e35 x1 (i2 x0 x1 x2) x2).symm : (i2 x0 x1 x2) = (op (op x1 (d1 (i2 x0 x1 x2) x2 x1)) x1)).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e17 x0 x1 x2)) : (op (op x1 (d1 (i2 x0 x1 x2) x2 x1)) x1) = (op (op x1 x0) x1)))
  have e52 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op h x1) (d2 x0 x1))) (e39 x0 x1).symm) : (i1 (op x0 x1) (d2 x0 x1)) = (i1 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1))).trans ((e8 (d2 x0 x1) x1) : (i1 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1)) = x1))
  have e74 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x2 x1))) (e41 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x2 x1)) = (d2 (op x1 (d1 (op x0 x1) x2 x1)) (d1 (op x0 x1) x2 x1))).trans ((e40 x1 (d1 (op x0 x1) x2 x1)) : (d2 (op x1 (d1 (op x0 x1) x2 x1)) (d1 (op x0 x1) x2 x1)) = x1))
  have e78 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1 x0) x2 (op x1 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2 (op x1 x0))) (e15 x1 x0 x0).symm) : (d1 (d1 x0 x1 x0) x2 (op x1 x0)) = (d1 (op (op (op x1 x0) x0) (op x1 x0)) x2 (op x1 x0))).trans ((e43 (op x1 x0) x0 x2) : (d1 (op (op (op x1 x0) x0) (op x1 x0)) x2 (op x1 x0)) = x0))
  have e80 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e35 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x2 (d1 x0 x3 x2)) x2) x1 x2)).trans ((e43 x2 (d1 x0 x3 x2) x1) : (d1 (op (op x2 (d1 x0 x3 x2)) x2) x1 x2) = (d1 x0 x3 x2)))
  have e83 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e43 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (op (op x1 (d1 x0 x0 x1)) x1) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x2 x1)) (e38 x1 x0)) : (d1 (op (op x1 (d1 x0 x0 x1)) x1) x2 x1) = (d1 (op (d2 x0 x1) x1) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e39 x0 x1)) : (d1 (op (d2 x0 x1) x1) x2 x1) = (d1 x0 x2 x1)))
  have e87 : ∀ (x0 x1 : M), (i1 x0 (d2 (d2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (d2 x0 x1) x1))) (e39 x0 x1).symm) : (i1 x0 (d2 (d2 x0 x1) x1)) = (i1 (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x1))).trans ((e52 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x1)) = x1))
  have e90 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x2 x3)) (e80 x0 x3 x2 x1).symm) : (i2 (d1 x0 x1 x2) x2 x3) = (i2 (d1 x0 x3 x2) x2 x3)).trans ((e16 x0 x3 x2) : (i2 (d1 x0 x3 x2) x2 x3) = x0))
  have e95 : ∀ (x0 x2 : M), (d2 (d2 x0 (i1 x0 x2)) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (d2 x0 h) h), (e87 x0 h)⟩) (d2 (d2 x0 (i1 x0 x2)) (i1 x0 x2)) x2 (e87 x0 (i1 x0 x2))
  have e96 : ∀ (x0 x1 : M), (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => ((e95 x0 x1) : (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)) = x1)
  obtain ⟨d3, e133⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e135 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e133 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e74 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e206 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x0) x1 x2) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 h x1 x2)) (e83 x0 x0 (d2 x2 x0))) : (d1 (d1 x0 x0 x0) x1 x2) = (d1 (d1 x0 (d2 x2 x0) x0) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (d1 x0 (d2 x2 x0) x0) x1 h)) (e39 x2 x0).symm) : (d1 (d1 x0 (d2 x2 x0) x0) x1 x2) = (d1 (d1 x0 (d2 x2 x0) x0) x1 (op (d2 x2 x0) x0)))).trans ((e78 x0 (d2 x2 x0) x1) : (d1 (d1 x0 (d2 x2 x0) x0) x1 (op (d2 x2 x0) x0)) = x0))
  have e219 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 x0 x1 x0) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x2 x3)) (e80 x0 x0 x0 x1).symm) : (d1 (d1 x0 x1 x0) x2 x3) = (d1 (d1 x0 x0 x0) x2 x3)).trans ((e206 x0 x2 x3) : (d1 (d1 x0 x0 x0) x2 x3) = x0))
  have e220 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x0) = (i2 x0 x1 x2) := fun x0 x1 x2 => (((e90 (d1 x0 x0 x0) x0 x1 x2).symm : (d1 x0 x0 x0) = (i2 (d1 (d1 x0 x0 x0) x0 x1) x1 x2)).trans ((congrArg (fun (h : M) => (i2 h x1 x2)) (e206 x0 x0 x1)) : (i2 (d1 (d1 x0 x0 x0) x0 x1) x1 x2) = (i2 x0 x1 x2)))
  have e225 : ∀ (x1 x2 x3 x4 : M), (d1 (d1 x4 x2 x3) x1 (d1 x4 x2 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d1 h x2 x3)) (fun (h : M) => ⟨(d1 h x1 h), (e219 h x1 x2 x3)⟩) (d1 (d1 x4 x2 x3) x1 (d1 x4 x2 x3)) x4 (e219 (d1 x4 x2 x3) x1 x2 x3)
  have e226 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 x0 x1 x2) x3 (d1 x0 x1 x2)) = x0 := fun x0 x1 x2 x3 => ((e225 x3 x1 x2 x0) : (d1 (d1 x0 x1 x2) x3 (d1 x0 x1 x2)) = x0)
  have e246 : ∀ (x0 x1 : M), (d1 x0 x0 x0) = (op (op x1 x0) x1) := fun x0 x1 => (((e220 x0 x1 x0) : (d1 x0 x0 x0) = (i2 x0 x1 x0)).trans ((e45 x0 x1 x0) : (i2 x0 x1 x0) = (op (op x1 x0) x1)))
  have e256 : ∀ (x0 x1 x2 x3 x4 : M), (i2 (d1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => (((e220 (d1 x0 x1 x2) x3 x4).symm : (i2 (d1 x0 x1 x2) x3 x4) = (d1 (d1 x0 x1 x2) (d1 x0 x1 x2) (d1 x0 x1 x2))).trans ((e226 x0 x1 x2 (d1 x0 x1 x2)) : (d1 (d1 x0 x1 x2) (d1 x0 x1 x2) (d1 x0 x1 x2)) = x0))
  have e465 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x2) x0) = x2 := fun x0 x1 x2 => ((((e20 (op (op x0 x1) x2) x0 x1).symm : (i1 (op (op x0 x1) x2) x0) = (i2 (op (op (op x0 x1) x2) (op x0 x1)) x1 x0)).trans ((congrArg (fun (h : M) => (i2 h x1 x0)) (e246 x2 (op x0 x1)).symm) : (i2 (op (op (op x0 x1) x2) (op x0 x1)) x1 x0) = (i2 (d1 x2 x2 x2) x1 x0))).trans ((e256 x2 x2 x2 x1 x0) : (i2 (d1 x2 x2 x2) x1 x0) = x2))
  have e484 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d2 (op x0 x1) h)) (e465 x0 x1 x2).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 x1) (i1 (op (op x0 x1) x2) x0))).trans ((congrArg (fun (h : M) => (d2 h (i1 (op (op x0 x1) x2) x0))) (e40 (op x0 x1) x2).symm) : (d2 (op x0 x1) (i1 (op (op x0 x1) x2) x0)) = (d2 (d2 (op (op x0 x1) x2) x2) (i1 (op (op x0 x1) x2) x0)))).trans ((congrArg (fun (h : M) => (d2 (d2 (op (op x0 x1) x2) h) (i1 (op (op x0 x1) x2) x0))) (e465 x0 x1 x2).symm) : (d2 (d2 (op (op x0 x1) x2) x2) (i1 (op (op x0 x1) x2) x0)) = (d2 (d2 (op (op x0 x1) x2) (i1 (op (op x0 x1) x2) x0)) (i1 (op (op x0 x1) x2) x0)))).trans ((e96 (op (op x0 x1) x2) x0) : (d2 (d2 (op (op x0 x1) x2) (i1 (op (op x0 x1) x2) x0)) (i1 (op (op x0 x1) x2) x0)) = x0))
  have e532 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e135 (op x1 x0) x0).symm : x0 = (d2 (op x1 x0) (d3 x0 (op x1 x0)))).trans ((e484 x1 x0 (d3 x0 (op x1 x0))) : (d2 (op x1 x0) (d3 x0 (op x1 x0))) = x1))
  intro ua ub
  exact (e532 ua ua).symm.trans (e532 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x2 x0) x0) (op x2 x1))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

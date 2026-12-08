import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 x1)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 x1)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 x0)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op x0 x0)) x0) (op x0 x0)) = x2)
    have s2_4 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 c911) c900) (op c910 c910)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op h (op c910 c910)) c910) (op c910 c910))) s2_4) : (op (op (op (op (op c910 c911) c900) (op c910 c910)) c910) (op c910 c910)) = (op (op (op (op (op c910 c911) c901) (op c910 c910)) c910) (op c910 c910)))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 c911) c901) (op c910 c910)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 x2) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 x2) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) c910) = (op (op c911 c901) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 x0)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op x0 x0)) x0) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op x0 x1) (i1 x2 x0 x1)) = x2)
    have s4_7 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 x1) x2) x0 x1) = x2)
    have s4_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i1 x1 (op x2 x3) (i1 x0 x2 x3)))) (s4_6 x2 x3 x0).symm) : (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3)))).trans ((s4_6 (op x2 x3) (i1 x0 x2 x3) x1) : (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1))
    have s4_15 : ∀ (x0 x1 x2 x3 x4 : M), (i1 x0 (op x1 x2) (i1 (op x3 x4) x1 x2)) = (i1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((s4_7 x3 x4 (i1 x0 (op x1 x2) (i1 (op x3 x4) x1 x2))).symm : (i1 x0 (op x1 x2) (i1 (op x3 x4) x1 x2)) = (i1 (op (op x3 x4) (i1 x0 (op x1 x2) (i1 (op x3 x4) x1 x2))) x3 x4)).trans ((congrArg (fun (h : M) => (i1 h x3 x4)) (s4_9 (op x3 x4) x0 x1 x2)) : (i1 (op (op x3 x4) (i1 x0 (op x1 x2) (i1 (op x3 x4) x1 x2))) x3 x4) = (i1 x0 x3 x4)))
    have s4_44 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 x2)) x2) (op x2 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x2 x2)) x2) (op x2 x2))) (s4_9 x2 x0 x0 x0).symm) : (op (op (op (op x0 x1) (op x2 x2)) x2) (op x2 x2)) = (op (op (op (op (op x2 (i1 x0 (op x0 x0) (i1 x2 x0 x0))) x1) (op x2 x2)) x2) (op x2 x2))).trans ((s4_5 x2 (i1 x0 (op x0 x0) (i1 x2 x0 x0)) x1) : (op (op (op (op (op x2 (i1 x0 (op x0 x0) (i1 x2 x0 x0))) x1) (op x2 x2)) x2) (op x2 x2)) = x1))
    have s4_55 : ∀ (x0 x1 x2 : M), (i1 x0 (op (op x1 x0) (op x2 x2)) x2) = (op x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x0) (op x2 x2)) x2)) (s4_44 x1 x0 x2).symm) : (i1 x0 (op (op x1 x0) (op x2 x2)) x2) = (i1 (op (op (op (op x1 x0) (op x2 x2)) x2) (op x2 x2)) (op (op x1 x0) (op x2 x2)) x2)).trans ((s4_7 (op (op x1 x0) (op x2 x2)) x2 (op x2 x2)) : (i1 (op (op (op (op x1 x0) (op x2 x2)) x2) (op x2 x2)) (op (op x1 x0) (op x2 x2)) x2) = (op x2 x2)))
    have s4_66 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_44 x0 x0 x1).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op (op x0 x0) (op x1 x1)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_44 (op (op x0 x0) (op x1 x1)) x1 x1) : (op (op (op (op (op (op x0 x0) (op x1 x1)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_81 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x1) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) h)) (s4_66 x1 x1).symm) : (op (op x0 (op x1 x1)) x1) = (op (op x0 (op x1 x1)) (op (op x1 x1) (op x1 x1)))).trans ((s4_66 x0 (op x1 x1)) : (op (op x0 (op x1 x1)) (op (op x1 x1) (op x1 x1))) = (op x1 x1)))
    have s4_92 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 (op x2 x2)) x2) = (i1 x0 x2 x2) := fun x0 x1 x2 => ((((s4_15 x0 x0 x0 (op x1 (op x2 x2)) x2).symm : (i1 x0 (op x1 (op x2 x2)) x2) = (i1 x0 (op x0 x0) (i1 (op (op x1 (op x2 x2)) x2) x0 x0))).trans ((congrArg (fun (h : M) => (i1 x0 (op x0 x0) (i1 h x0 x0))) (s4_81 x1 x2)) : (i1 x0 (op x0 x0) (i1 (op (op x1 (op x2 x2)) x2) x0 x0)) = (i1 x0 (op x0 x0) (i1 (op x2 x2) x0 x0)))).trans ((s4_15 x0 x0 x0 x2 x2) : (i1 x0 (op x0 x0) (i1 (op x2 x2) x0 x0)) = (i1 x0 x2 x2)))
    have s4_110 : ∀ (x0 x1 : M), (i1 x0 x1 x1) = (op x1 x1) := fun x0 x1 => (((s4_92 x0 (op x0 x0) x1).symm : (i1 x0 x1 x1) = (i1 x0 (op (op x0 x0) (op x1 x1)) x1)).trans ((s4_55 x0 x0 x1) : (i1 x0 (op (op x0 x0) (op x1 x1)) x1) = (op x1 x1)))
    have s4_111 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((s4_66 x0 x0).symm : x0 = (op (op x0 x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (s4_110 x1 x0).symm) : (op (op x0 x0) (op x0 x0)) = (op (op x0 x0) (i1 x1 x0 x0)))).trans ((s4_6 x0 x0 x1) : (op (op x0 x0) (i1 x1 x0 x0)) = x1))
    exact (((s4_111 c900 c900).symm : c900 = c900).trans ((s4_111 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i2 x3 x1 x2)) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 x0)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op x0 x0)) x0) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op x0 x1) (i1 x2 x0 x1)) = x2)
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (i2 x1 x2 x0)) x2) = x1 := fun x0 x1 x2 => ((e4 x2 x0 x1) : (op (op x0 (i2 x1 x2 x0)) x2) = x1)
  have e15 : ∀ (x0 x2 x3 : M), (op x0 (i2 (op x3 x2) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (i2 h x2 x0)), (e9 x0 h x2)⟩) (op x0 (i2 (op x3 x2) x2 x0)) x3 (e9 x0 (op x3 x2) x2)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (i2 x0 x1 x0)) := ⟨fun x0 x1 => (op x0 (i2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x0 x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op x0 (i2 x0 x1 x0)) = (d1 x0 x1))
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e16 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x0 (i2 x0 x1 x0)) x1)).trans ((e9 x0 x0 x1) : (op (op x0 (i2 x0 x1 x0)) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e16 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x0 x1) (i2 (op x0 x1) x1 (op x0 x1)))).trans ((e15 (op x0 x1) x1 x0) : (op (op x0 x1) (i2 (op x0 x1) x1 (op x0 x1))) = x0))
  have e20 : ∀ (x0 x1 x2 : M), (op x0 (i2 (op x1 x2) x2 x0)) = x1 := fun x0 x1 x2 => ((e15 x0 x2 x1) : (op x0 (i2 (op x1 x2) x2 x0)) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (i1 x2 x0 (i2 x0 x1 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x2 x0 (i2 x0 x1 x0)))) (e17 x0 x1).symm) : (op (d1 x0 x1) (i1 x2 x0 (i2 x0 x1 x0))) = (op (op x0 (i2 x0 x1 x0)) (i1 x2 x0 (i2 x0 x1 x0)))).trans ((e7 x0 (i2 x0 x1 x0) x2) : (op (op x0 (i2 x0 x1 x0)) (i1 x2 x0 (i2 x0 x1 x0))) = x2))
  have e41 : ∀ (x0 x1 x2 : M), (d1 x0 (i2 (op x0 x1) x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i2 (op x0 x1) x1 x2))) (e20 x2 x0 x1).symm) : (d1 x0 (i2 (op x0 x1) x1 x2)) = (d1 (op x2 (i2 (op x0 x1) x1 x2)) (i2 (op x0 x1) x1 x2))).trans ((e19 x2 (i2 (op x0 x1) x1 x2)) : (d1 (op x2 (i2 (op x0 x1) x1 x2)) (i2 (op x0 x1) x1 x2)) = x2))
  have e77 : ∀ (x0 x1 x3 : M), (i2 (op x0 x1) x1 (d1 x0 x3)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(i2 (op x0 x1) x1 h), (e41 x0 x1 h)⟩) (i2 (op x0 x1) x1 (d1 x0 x3)) x3 (e41 x0 x1 (d1 x0 x3))
  obtain ⟨d2, e78⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (i2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e80 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e78 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i2 (op x0 x1) x1 x1))).trans ((e41 x0 x1 x1) : (d1 x0 (i2 (op x0 x1) x1 x1)) = x1))
  have e81 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e78 (d1 x0 x1) x0) : (d2 (d1 x0 x1) x0) = (i2 (op x0 (d1 x0 x1)) (d1 x0 x1) (d1 x0 x1))).trans ((e77 x0 (d1 x0 x1) x1) : (i2 (op x0 (d1 x0 x1)) (d1 x0 x1) (d1 x0 x1)) = x1))
  have e87 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e80 x1 x0).symm) : (op x0 (d2 x0 x1)) = (op (d1 x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e18 x1 (d2 x0 x1)) : (op (d1 x1 (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e92 : ∀ (x0 x1 : M), (d2 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e19 x0 x1).symm) : (d2 x0 (op x0 x1)) = (d2 (d1 (op x0 x1) x1) (op x0 x1))).trans ((e81 (op x0 x1) x1) : (d2 (d1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e195 : ∀ (x0 x1 x3 : M), (i1 (op (d1 x0 x1) x3) x0 (i2 x0 x1 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (d1 x0 x1) h)) (fun (h : M) => ⟨(i1 h x0 (i2 x0 x1 x0)), (e31 x0 x1 h)⟩) (i1 (op (d1 x0 x1) x3) x0 (i2 x0 x1 x0)) x3 (e31 x0 x1 (op (d1 x0 x1) x3))
  obtain ⟨d3, e196⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (i1 x0 x1 (i2 x1 x2 x1)) := ⟨fun x0 x1 x2 => (i1 x0 x1 (i2 x1 x2 x1)), fun x0 x1 x2 => rfl⟩
  have e198 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (d3 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e196 x2 x0 x1)) : (op (d1 x0 x1) (d3 x2 x0 x1)) = (op (d1 x0 x1) (i1 x2 x0 (i2 x0 x1 x0)))).trans ((e31 x0 x1 x2) : (op (d1 x0 x1) (i1 x2 x0 (i2 x0 x1 x0))) = x2))
  have e199 : ∀ (x0 x1 x2 : M), (d3 (op (d1 x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => (((e196 (op (d1 x0 x1) x2) x0 x1) : (d3 (op (d1 x0 x1) x2) x0 x1) = (i1 (op (d1 x0 x1) x2) x0 (i2 x0 x1 x0))).trans ((e195 x0 x1 x2) : (i1 (op (d1 x0 x1) x2) x0 (i2 x0 x1 x0)) = x2))
  have e213 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 (op x0 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d3 x1 (op x0 x2) x2))) (e19 x0 x2).symm) : (op x0 (d3 x1 (op x0 x2) x2)) = (op (d1 (op x0 x2) x2) (d3 x1 (op x0 x2) x2))).trans ((e198 (op x0 x2) x2 x1) : (op (d1 (op x0 x2) x2) (d3 x1 (op x0 x2) x2)) = x1))
  have e225 : ∀ (x0 x1 : M), (d3 x0 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0 x1)) (e18 x0 x1).symm) : (d3 x0 x0 x1) = (d3 (op (d1 x0 x1) x1) x0 x1)).trans ((e199 x0 x1 x1) : (d3 (op (d1 x0 x1) x1) x0 x1) = x1))
  have e241 : ∀ (x0 x1 x2 : M), (d3 x0 (op x1 x2) x2) = (d2 x1 x0) := fun x0 x1 x2 => (((e92 x1 (d3 x0 (op x1 x2) x2)).symm : (d3 x0 (op x1 x2) x2) = (d2 x1 (op x1 (d3 x0 (op x1 x2) x2)))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e213 x1 x0 x2)) : (d2 x1 (op x1 (d3 x0 (op x1 x2) x2))) = (d2 x1 x0)))
  have e525 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) (op x3 (op x0 x0))) (op x0 x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op (op x0 x1) h) (op x0 x0)) x0), (e6 x0 x1 h)⟩) (op (op (op (op x0 x1) (op x3 (op x0 x0))) (op x0 x0)) x0) x3 (e6 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d5, e526⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op (op (op x1 x0) x0) (op x1 x1)) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e528 : ∀ (x0 x1 : M), (op (d5 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e526 x0 x1)) : (op (d5 x0 x1) (op x1 x1)) = (op (op (op (op (op x1 x0) x0) (op x1 x1)) x1) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op (op x1 x0) x0) (op x1 x1)) x1) (op x1 x1)) = x0))
  have e529 : ∀ (x0 x1 : M), (d5 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e526 (op x0 (op x1 x1)) x1) : (d5 (op x0 (op x1 x1)) x1) = (op (op (op (op x1 (op x0 (op x1 x1))) (op x0 (op x1 x1))) (op x1 x1)) x1)).trans ((e525 x1 (op x0 (op x1 x1)) x0) : (op (op (op (op x1 (op x0 (op x1 x1))) (op x0 (op x1 x1))) (op x1 x1)) x1) = x0))
  have e530 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 (op x0 x0))) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => ((e525 x0 x1 x2) : (op (op (op (op x0 x1) (op x2 (op x0 x0))) (op x0 x0)) x0) = x2)
  have e564 : ∀ (x0 x1 : M), (d1 x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e528 x0 x1).symm) : (d1 x0 (op x1 x1)) = (d1 (op (d5 x0 x1) (op x1 x1)) (op x1 x1))).trans ((e19 (d5 x0 x1) (op x1 x1)) : (d1 (op (d5 x0 x1) (op x1 x1)) (op x1 x1)) = (d5 x0 x1)))
  have e567 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (op x2 x2)) = (d2 (d5 x1 x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 x0 h (op x2 x2))) (e528 x1 x2).symm) : (d3 x0 x1 (op x2 x2)) = (d3 x0 (op (d5 x1 x2) (op x2 x2)) (op x2 x2))).trans ((e241 x0 (d5 x1 x2) (op x2 x2)) : (d3 x0 (op (d5 x1 x2) (op x2 x2)) (op x2 x2)) = (d2 (d5 x1 x2) x0)))
  obtain ⟨d7, e601⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e602 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d7 x0 x1) := fun x0 x1 => ((e601 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d7 x0 x1))
  have e619 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d7 (d1 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e18 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (d1 x0 x1) x1) (op x1 x1))).trans ((e602 (d1 x0 x1) x1) : (op (op (d1 x0 x1) x1) (op x1 x1)) = (d7 (d1 x0 x1) x1)))
  have e639 : ∀ (x0 x1 : M), (d5 (d7 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e602 x0 x1).symm) : (d5 (d7 x0 x1) x1) = (d5 (op (op x0 x1) (op x1 x1)) x1)).trans ((e529 (op x0 x1) x1) : (d5 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e813 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (d5 x1 x0) x1) := fun x0 x1 => (((e225 x1 (op x0 x0)).symm : (op x0 x0) = (d3 x1 x1 (op x0 x0))).trans ((e567 x1 x1 x0) : (d3 x1 x1 (op x0 x0)) = (d2 (d5 x1 x0) x1)))
  have e829 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (d5 x1 x2) x1)) = (d5 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h)) (e813 x2 x1).symm) : (d1 x0 (d2 (d5 x1 x2) x1)) = (d1 x0 (op x2 x2))).trans ((e564 x0 x2) : (d1 x0 (op x2 x2)) = (d5 x0 x2)))
  have e865 : ∀ (x0 x1 x2 : M), (d5 (op x0 (d2 (d5 x1 x2) x1)) x2) = x0 := fun x0 x1 x2 => (((e829 (op x0 (d2 (d5 x1 x2) x1)) x1 x2).symm : (d5 (op x0 (d2 (d5 x1 x2) x1)) x2) = (d1 (op x0 (d2 (d5 x1 x2) x1)) (d2 (d5 x1 x2) x1))).trans ((e19 x0 (d2 (d5 x1 x2) x1)) : (d1 (op x0 (d2 (d5 x1 x2) x1)) (d2 (d5 x1 x2) x1)) = x0))
  have e913 : ∀ (x1 x2 x3 : M), (op (d5 x3 x2) (d2 (d5 x1 x2) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d5 h x2)) (fun (h : M) => ⟨(op h (d2 (d5 x1 x2) x1)), (e865 h x1 x2)⟩) (op (d5 x3 x2) (d2 (d5 x1 x2) x1)) x3 (e865 (d5 x3 x2) x1 x2)
  obtain ⟨d8, e914⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (op x0 (d2 (d5 x0 x1) x0)) := ⟨fun x0 x1 => (op x0 (d2 (d5 x0 x1) x0)), fun x0 x1 => rfl⟩
  have e915 : ∀ (x0 x1 : M), (op x0 (d2 (d5 x0 x1) x0)) = (d8 x0 x1) := fun x0 x1 => ((e914 x0 x1).symm : (op x0 (d2 (d5 x0 x1) x0)) = (d8 x0 x1))
  have e917 : ∀ (x0 x1 : M), (d8 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((e914 (d5 x0 x1) x1) : (d8 (d5 x0 x1) x1) = (op (d5 x0 x1) (d2 (d5 (d5 x0 x1) x1) (d5 x0 x1)))).trans ((e913 (d5 x0 x1) x1 x0) : (op (d5 x0 x1) (d2 (d5 (d5 x0 x1) x1) (d5 x0 x1))) = x0))
  have e937 : ∀ (x0 x1 : M), (d8 (op x0 x1) x1) = (d7 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d8 h x1)) (e639 x0 x1).symm) : (d8 (op x0 x1) x1) = (d8 (d5 (d7 x0 x1) x1) x1)).trans ((e917 (d7 x0 x1) x1) : (d8 (d5 (d7 x0 x1) x1) x1) = (d7 x0 x1)))
  have e958 : ∀ (x0 x1 : M), (d7 (d1 x0 x1) x1) = (d8 x0 x1) := fun x0 x1 => ((((e619 x0 x1).symm : (d7 (d1 x0 x1) x1) = (op x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e813 x1 x0)) : (op x0 (op x1 x1)) = (op x0 (d2 (d5 x0 x1) x0)))).trans ((e915 x0 x1) : (op x0 (d2 (d5 x0 x1) x0)) = (d8 x0 x1)))
  have e2741 : ∀ (x0 x1 x2 : M), (op (d8 (op (op x0 x1) (d8 x2 x0)) x0) x0) = x2 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op h x0)) (e958 (op (op x0 x1) (d8 x2 x0)) x0).symm) : (op (d8 (op (op x0 x1) (d8 x2 x0)) x0) x0) = (op (d7 (d1 (op (op x0 x1) (d8 x2 x0)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e619 (op (op x0 x1) (d8 x2 x0)) x0).symm) : (op (d7 (d1 (op (op x0 x1) (d8 x2 x0)) x0) x0) x0) = (op (op (op (op x0 x1) (d8 x2 x0)) (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) (op x0 x0)) x0)) (e958 x2 x0).symm) : (op (op (op (op x0 x1) (d8 x2 x0)) (op x0 x0)) x0) = (op (op (op (op x0 x1) (d7 (d1 x2 x0) x0)) (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) (op x0 x0)) x0)) (e619 x2 x0).symm) : (op (op (op (op x0 x1) (d7 (d1 x2 x0) x0)) (op x0 x0)) x0) = (op (op (op (op x0 x1) (op x2 (op x0 x0))) (op x0 x0)) x0))).trans ((e530 x0 x1 x2) : (op (op (op (op x0 x1) (op x2 (op x0 x0))) (op x0 x0)) x0) = x2))
  have e2742 : ∀ (x0 x1 x3 : M), (d8 (op (op x0 x1) (d8 (op x3 x0) x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(d8 (op (op x0 x1) (d8 h x0)) x0), (e2741 x0 x1 h)⟩) (d8 (op (op x0 x1) (d8 (op x3 x0) x0)) x0) x3 (e2741 x0 x1 (op x3 x0))
  have e2743 : ∀ (x0 x1 x2 : M), (d8 (op (op x0 x1) (d7 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d8 (op (op x0 x1) h) x0)) (e937 x2 x0).symm) : (d8 (op (op x0 x1) (d7 x2 x0)) x0) = (d8 (op (op x0 x1) (d8 (op x2 x0) x0)) x0)).trans ((e2742 x0 x1 x2) : (d8 (op (op x0 x1) (d8 (op x2 x0) x0)) x0) = x2))
  have e2814 : ∀ (x0 x1 x2 : M), (d8 (op x0 (d7 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d8 (op h (d7 x1 x2)) x2)) (e87 x2 x0).symm) : (d8 (op x0 (d7 x1 x2)) x2) = (d8 (op (op x2 (d2 x2 x0)) (d7 x1 x2)) x2)).trans ((e2743 x2 (d2 x2 x0) x1) : (d8 (op (op x2 (d2 x2 x0)) (d7 x1 x2)) x2) = x1))
  have e2975 : ∀ (x0 x1 x2 : M), (d8 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d8 h x1)) (e18 x0 (d7 x2 x1)).symm) : (d8 x0 x1) = (d8 (op (d1 x0 (d7 x2 x1)) (d7 x2 x1)) x1)).trans ((e2814 (d1 x0 (d7 x2 x1)) x2 x1) : (d8 (op (d1 x0 (d7 x2 x1)) (d7 x2 x1)) x1) = x2))
  intro ua ub
  exact (e2975 ua ua ua).symm.trans (e2975 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 x1)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

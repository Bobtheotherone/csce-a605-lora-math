import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x2) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x2) (op x0 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x1) (op x2 x0)))) = x2)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op (op c900 c900) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op (op c900 c900) h)))) s2_4) : (op c910 (op c910 (op (op c900 c900) (op c900 c910)))) = (op c910 (op c910 (op (op c900 c900) (op c901 c910)))))).trans ((s2_3 c910 c900 c901) : (op c910 (op c910 (op (op c900 c900) (op c901 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c911) (op c900 c910)) = (op (op c911 c911) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x1) (op x2 x0)))) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
    have s4_8 : (op (op c911 c911) (op c900 c910)) = (op (op c911 c911) (op c901 c910)) := (hyp : (op (op c911 c911) (op c900 c910)) = (op (op c911 c911) (op c901 c910)))
    have s4_9 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) x2))) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x1) h)))) (s4_6 x2 x0).symm) : (op x0 (op x0 (op (op x1 x1) x2))) = (op x0 (op x0 (op (op x1 x1) (op (i1 x2 x0) x0))))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op x0 (op x0 (op (op x1 x1) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
    have s4_25 : ∀ (x0 : M), (i1 (op c900 c910) x0) = (i1 (op c901 c910) x0) := fun x0 => ((((s4_9 x0 c911 (op c900 c910)).symm : (i1 (op c900 c910) x0) = (op x0 (op x0 (op (op c911 c911) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) s4_8) : (op x0 (op x0 (op (op c911 c911) (op c900 c910)))) = (op x0 (op x0 (op (op c911 c911) (op c901 c910)))))).trans ((s4_9 x0 c911 (op c901 c910)) : (op x0 (op x0 (op (op c911 c911) (op c901 c910)))) = (i1 (op c901 c910) x0)))
    have s4_30 : c900 = c901 := ((((s4_7 c900 c910).symm : c900 = (i1 (op c900 c910) c910)).trans ((s4_25 c910) : (i1 (op c900 c910) c910) = (i1 (op c901 c910) c910))).trans ((s4_7 c901 c910) : (i1 (op c901 c910) c910) = c901))
    exact (s4_30 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 x2) (op (i2 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x2) (op x0 x1))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x2) (op x0 x1))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x1) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x1) (op x2 x0)))) = x2)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (i2 x1 x2 x0) x2)) = x1 := fun x0 x1 x2 => ((e4 x2 x0 x1) : (op (op x0 x0) (op (i2 x1 x2 x0) x2)) = x1)
  have e13 : ∀ (x0 x2 x3 : M), (op (i2 (op (op x0 x0) x3) x2 x0) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (i2 h x2 x0) x2), (e9 x0 h x2)⟩) (op (i2 (op (op x0 x0) x3) x2 x0) x2) x3 (e9 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (i2 x0 x0 x1) x0) := ⟨fun x0 x1 => (op (i2 x0 x0 x1) x0), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e14 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (i2 x1 x1 x0) x1))).trans ((e9 x0 x1 x1) : (op (op x0 x0) (op (i2 x1 x1 x0) x1)) = x1))
  have e17 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e14 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (i2 (op (op x0 x0) x1) (op (op x0 x0) x1) x0) (op (op x0 x0) x1))).trans ((e13 x0 (op (op x0 x0) x1) x1) : (op (i2 (op (op x0 x0) x1) (op (op x0 x0) x1) x0) (op (op x0 x0) x1)) = x1))
  have e22 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e16 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e31 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 x1))) (e22 x1 x0).symm) : (op (i1 x0 (d1 x0 x1)) (d1 x2 x1)) = (op (op x1 x1) (d1 x2 x1))).trans ((e16 x1 x2) : (op (op x1 x1) (d1 x2 x1)) = x2))
  have e33 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e22 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e17 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (op (i1 x0 (d1 x0 x1)) x0) = (d2 x0 x1) := fun x0 x1 => ((e45 x0 x1).symm : (op (i1 x0 (d1 x0 x1)) x0) = (d2 x0 x1))
  have e47 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e45 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (i1 x0 (d1 x0 x1)) x0) x1)).trans ((e33 x0 x1 x0) : (d1 (op (i1 x0 (d1 x0 x1)) x0) x1) = x0))
  have e54 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e47 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d2 x1 x0) x0))).trans ((e16 x0 (d2 x1 x0)) : (op (op x0 x0) (d1 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e59 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (d1 x0 x1)) h)) (e47 x2 x1).symm) : (op (i1 x0 (d1 x0 x1)) x2) = (op (i1 x0 (d1 x0 x1)) (d1 (d2 x2 x1) x1))).trans ((e31 x0 x1 (d2 x2 x1)) : (op (i1 x0 (d1 x0 x1)) (d1 (d2 x2 x1) x1)) = (d2 x2 x1)))
  have e62 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x0) = (i1 x0 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e46 x0 x1).symm) : (i1 (d2 x0 x1) x0) = (i1 (op (i1 x0 (d1 x0 x1)) x0) x0)).trans ((e8 (i1 x0 (d1 x0 x1)) x0) : (i1 (op (i1 x0 (d1 x0 x1)) x0) x0) = (i1 x0 (d1 x0 x1))))
  have e88 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d2 (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e54 x2 (op x1 x0)).symm) : (op x0 (op x0 (d2 (op x1 x0) x2))) = (op x0 (op x0 (op (op x2 x2) (op x1 x0))))).trans ((e6 x0 x2 x1) : (op x0 (op x0 (op (op x2 x2) (op x1 x0)))) = x1))
  have e89 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op (op x0 x3) x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (d2 (op h x0) x2)), (e88 x0 h x2)⟩) (op x0 (d2 (op (op x0 x3) x0) x2)) x3 (e88 x0 (op x0 x3) x2)
  obtain ⟨d3, e90⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d2 (op x0 x1) x0)) := ⟨fun x0 x1 => (op x1 (d2 (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e91 : ∀ (x0 x1 : M), (op x0 (d2 (op x1 x0) x1)) = (d3 x1 x0) := fun x0 x1 => ((e90 x1 x0).symm : (op x0 (d2 (op x1 x0) x1)) = (d3 x1 x0))
  have e93 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e90 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (op x0 (d2 (op (op x0 x1) x0) (op x0 x1)))).trans ((e89 x0 (op x0 x1) x1) : (op x0 (d2 (op (op x0 x1) x0) (op x0 x1))) = x1))
  have e94 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op (op x0 x1) x0) x2)) = x1 := fun x0 x1 x2 => ((e89 x0 x2 x1) : (op x0 (d2 (op (op x0 x1) x0) x2)) = x1)
  have e95 : ∀ (x0 x2 x3 : M), (d2 (op (op x0 (op x0 x3)) x0) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d2 (op h x0) x2), (e88 x0 h x2)⟩) (d2 (op (op x0 (op x0 x3)) x0) x2) x3 (e88 x0 (op x0 (op x0 x3)) x2)
  have e96 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 (op x0 x1)) x0) x2) = x1 := fun x0 x1 x2 => ((e95 x0 x2 x1) : (d2 (op (op x0 (op x0 x1)) x0) x2) = x1)
  have e97 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 (d2 x3 x2))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (d2 h x2)))) (fun (h : M) => ⟨(op h x0), (e88 x0 h x2)⟩) (op (op x0 (op x0 (d2 x3 x2))) x0) x3 (e88 x0 (op x0 (op x0 (d2 x3 x2))) x2)
  have e98 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (d2 x1 x2))) x0) = x1 := fun x0 x1 x2 => ((e97 x0 x2 x1) : (op (op x0 (op x0 (d2 x1 x2))) x0) = x1)
  have e139 : ∀ (x0 x1 : M), (op x0 (d2 (d2 x0 x0) x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (d2 h x1))) (e59 x0 x0 x0).symm) : (op x0 (d2 (d2 x0 x0) x1)) = (op x0 (d2 (op (i1 x0 (d1 x0 x0)) x0) x1))).trans ((congrArg (fun (h : M) => (op x0 (d2 (op h x0) x1))) (e22 x0 x0).symm) : (op x0 (d2 (op (i1 x0 (d1 x0 x0)) x0) x1)) = (op x0 (d2 (op (op x0 x0) x0) x1)))).trans ((e94 x0 x0 x1) : (op x0 (d2 (op (op x0 x0) x0) x1)) = x0))
  have e174 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e98 x0 x0 x2).symm) : (d2 x0 x1) = (d2 (op (op x0 (op x0 (d2 x0 x2))) x0) x1)).trans ((e96 x0 (d2 x0 x2) x1) : (d2 (op (op x0 (op x0 (d2 x0 x2))) x0) x1) = (d2 x0 x2)))
  have e183 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e174 x0 x2 x1).symm) : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x2) x2)).trans ((e47 x0 x2) : (d1 (d2 x0 x2) x2) = x0))
  have e188 : ∀ (x0 x1 x2 : M), (op x0 x0) = (i1 x1 (d1 x1 x2)) := fun x0 x1 x2 => ((((e22 x0 (d2 x1 x2)) : (op x0 x0) = (i1 (d2 x1 x2) (d1 (d2 x1 x2) x0))).trans ((congrArg (fun (h : M) => (i1 (d2 x1 x2) h)) (e183 x1 x2 x0)) : (i1 (d2 x1 x2) (d1 (d2 x1 x2) x0)) = (i1 (d2 x1 x2) x1))).trans ((e62 x1 x2) : (i1 (d2 x1 x2) x1) = (i1 x1 (d1 x1 x2))))
  have e219 : ∀ (x0 x1 : M), (d2 (d2 x0 x0) x1) = (d3 x0 x0) := fun x0 x1 => (((e93 x0 (d2 (d2 x0 x0) x1)).symm : (d2 (d2 x0 x0) x1) = (d3 (op x0 (d2 (d2 x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e139 x0 x1)) : (d3 (op x0 (d2 (d2 x0 x0) x1)) x0) = (d3 x0 x0)))
  have e224 : ∀ (x0 x1 x2 : M), (op x0 (d2 (d2 x0 x1) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d2 h x2))) (e174 x0 x0 x1).symm) : (op x0 (d2 (d2 x0 x1) x2)) = (op x0 (d2 (d2 x0 x0) x2))).trans ((e139 x0 x2) : (op x0 (d2 (d2 x0 x0) x2)) = x0))
  have e229 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => (((e22 x0 x0) : (op x0 x0) = (i1 x0 (d1 x0 x0))).trans ((e188 x1 x0 x0).symm : (i1 x0 (d1 x0 x0)) = (op x1 x1)))
  have e240 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (op x1 x1) x1) := fun x0 x1 => (((e229 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e54 x1 (op x1 x1)) : (op (op x1 x1) (op x1 x1)) = (d2 (op x1 x1) x1)))
  have e293 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => ((((e54 x0 x0).symm : (d2 x0 x0) = (op (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e224 x0 x1 x0).symm) : (op (op x0 x0) x0) = (op (op x0 (op x0 (d2 (d2 x0 x1) x0))) x0))).trans ((e98 x0 (d2 x0 x1) x0) : (op (op x0 (op x0 (d2 (d2 x0 x1) x0))) x0) = (d2 x0 x1)))
  have e297 : ∀ (x0 x1 : M), (i1 x0 (d1 x0 x1)) = (op x0 x0) := fun x0 x1 => (((((e62 x0 x1).symm : (i1 x0 (d1 x0 x1)) = (i1 (d2 x0 x1) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e293 x0 x1).symm) : (i1 (d2 x0 x1) x0) = (i1 (d2 x0 x0) x0))).trans ((e62 x0 x0) : (i1 (d2 x0 x0) x0) = (i1 x0 (d1 x0 x0)))).trans ((e22 x0 x0).symm : (i1 x0 (d1 x0 x0)) = (op x0 x0)))
  have e309 : ∀ (x0 x1 : M), (d3 x0 x0) = (op x0 (op x1 x1)) := fun x0 x1 => (((e91 x0 x0).symm : (d3 x0 x0) = (op x0 (d2 (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e240 x1 x0).symm) : (op x0 (d2 (op x0 x0) x0)) = (op x0 (op x1 x1))))
  have e417 : ∀ (x0 x1 : M), (d2 (op (d3 x0 x0) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x0) x1)) (e309 x0 x0)) : (d2 (op (d3 x0 x0) x0) x1) = (d2 (op (op x0 (op x0 x0)) x0) x1)).trans ((e96 x0 x0 x1) : (d2 (op (op x0 (op x0 x0)) x0) x1) = x0))
  have e513 : ∀ (x1 x2 : M), (op (d3 (d2 x2 x1) (d2 x2 x1)) (d2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op (d3 h h) h), (e417 h x1)⟩) (op (d3 (d2 x2 x1) (d2 x2 x1)) (d2 x2 x1)) x2 (e417 (d2 x2 x1) x1)
  obtain ⟨d4, e514⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (d3 x0 x0) x0) := ⟨fun x0 => (op (d3 x0 x0) x0), fun x0 => rfl⟩
  have e515 : ∀ (x0 : M), (op (d3 x0 x0) x0) = (d4 x0) := fun x0 => ((e514 x0).symm : (op (d3 x0 x0) x0) = (d4 x0))
  have e516 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e514 x0)) : (d2 (d4 x0) x1) = (d2 (op (d3 x0 x0) x0) x1)).trans ((e417 x0 x1) : (d2 (op (d3 x0 x0) x0) x1) = x0))
  have e517 : ∀ (x0 x1 : M), (d4 (d2 x0 x1)) = x0 := fun x0 x1 => (((e514 (d2 x0 x1)) : (d4 (d2 x0 x1)) = (op (d3 (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1))).trans ((e513 x1 x0) : (op (d3 (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) = x0))
  have e531 : ∀ (x0 : M), (op (d4 x0) (d4 x0)) = (i1 x0 (d4 x0)) := fun x0 => ((((e297 (d4 x0) x0).symm : (op (d4 x0) (d4 x0)) = (i1 (d4 x0) (d1 (d4 x0) x0))).trans ((e62 (d4 x0) x0).symm : (i1 (d4 x0) (d1 (d4 x0) x0)) = (i1 (d2 (d4 x0) x0) (d4 x0)))).trans ((congrArg (fun (h : M) => (i1 h (d4 x0))) (e516 x0 x0)) : (i1 (d2 (d4 x0) x0) (d4 x0)) = (i1 x0 (d4 x0))))
  have e532 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (d4 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 h)) x0)) (e516 x1 x0).symm) : (op (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 (d2 (d4 x1) x0))) x0)).trans ((e98 x0 (d4 x1) x0) : (op (op x0 (op x0 (d2 (d4 x1) x0))) x0) = (d4 x1)))
  have e533 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e516 x0 x0).symm) : (d1 x0 x1) = (d1 (d2 (d4 x0) x0) x1)).trans ((e183 (d4 x0) x0 x1) : (d1 (d2 (d4 x0) x0) x1) = (d4 x0)))
  have e535 : ∀ (x0 x1 : M), (op (d4 x0) (d2 x0 x1)) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0) (d2 h x1))) (e516 x0 x0).symm) : (op (d4 x0) (d2 x0 x1)) = (op (d4 x0) (d2 (d2 (d4 x0) x0) x1))).trans ((e224 (d4 x0) x0 x1) : (op (d4 x0) (d2 (d2 (d4 x0) x0) x1)) = (d4 x0)))
  have e538 : ∀ (x0 : M), (d4 (d3 x0 x0)) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e219 x0 x0).symm) : (d4 (d3 x0 x0)) = (d4 (d2 (d2 x0 x0) x0))).trans ((e517 (d2 x0 x0) x0) : (d4 (d2 (d2 x0 x0) x0)) = (d2 x0 x0)))
  have e551 : ∀ (x0 x1 : M), (d2 x0 x0) = (d4 (op x0 (op x1 x1))) := fun x0 x1 => (((e538 x0).symm : (d2 x0 x0) = (d4 (d3 x0 x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e309 x0 x1)) : (d4 (d3 x0 x0)) = (d4 (op x0 (op x1 x1)))))
  have e576 : ∀ (x0 : M), (i1 x0 (d4 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 x0 h)) (e533 x0 x0).symm) : (i1 x0 (d4 x0)) = (i1 x0 (d1 x0 x0))).trans ((e297 x0 x0) : (i1 x0 (d1 x0 x0)) = (op x0 x0)))
  have e627 : ∀ (x0 : M), (op (d4 (d4 x0)) x0) = (d4 (d4 x0)) := fun x0 => (((congrArg (fun (h : M) => (op (d4 (d4 x0)) h)) (e516 x0 x0).symm) : (op (d4 (d4 x0)) x0) = (op (d4 (d4 x0)) (d2 (d4 x0) x0))).trans ((e535 (d4 x0) x0) : (op (d4 (d4 x0)) (d2 (d4 x0) x0)) = (d4 (d4 x0))))
  have e679 : ∀ (x0 : M), (op (d4 x0) (d4 x0)) = (op x0 x0) := fun x0 => (((e531 x0) : (op (d4 x0) (d4 x0)) = (i1 x0 (d4 x0))).trans ((e576 x0) : (i1 x0 (d4 x0)) = (op x0 x0)))
  have e724 : ∀ (x0 x1 : M), (d4 (op (d4 x0) (op x1 x1))) = x0 := fun x0 x1 => (((e551 (d4 x0) x1).symm : (d4 (op (d4 x0) (op x1 x1))) = (d2 (d4 x0) (d4 x0))).trans ((e516 x0 (d4 x0)) : (d2 (d4 x0) (d4 x0)) = x0))
  obtain ⟨d5, e746⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (d4 x0) (op x0 x0)) := ⟨fun x0 => (op (d4 x0) (op x0 x0)), fun x0 => rfl⟩
  have e748 : ∀ (x0 : M), (d4 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e746 x0)) : (d4 (d5 x0)) = (d4 (op (d4 x0) (op x0 x0)))).trans ((e724 x0 x0) : (d4 (op (d4 x0) (op x0 x0))) = x0))
  have e767 : ∀ (x0 x1 : M), (d2 x0 x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e748 x0).symm) : (d2 x0 x1) = (d2 (d4 (d5 x0)) x1)).trans ((e516 (d5 x0) x1) : (d2 (d4 (d5 x0)) x1) = (d5 x0)))
  have e772 : ∀ (x0 x1 : M), (op x0 (d2 (d5 x0) x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (d2 (d5 x0) x1))) (e748 x0).symm) : (op x0 (d2 (d5 x0) x1)) = (op (d4 (d5 x0)) (d2 (d5 x0) x1))).trans ((e535 (d5 x0) x1) : (op (d4 (d5 x0)) (d2 (d5 x0) x1)) = (d4 (d5 x0)))).trans ((e748 x0) : (d4 (d5 x0)) = x0))
  have e807 : ∀ (x0 : M), (op x0 (d5 (d5 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e767 (d5 x0) x0).symm) : (op x0 (d5 (d5 x0))) = (op x0 (d2 (d5 x0) x0))).trans ((e772 x0 x0) : (op x0 (d2 (d5 x0) x0)) = x0))
  have e810 : ∀ (x0 : M), (d3 x0 x0) = (d5 (d5 x0)) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e807 x0).symm) : (d3 x0 x0) = (d3 (op x0 (d5 (d5 x0))) x0)).trans ((e93 x0 (d5 (d5 x0))) : (d3 (op x0 (d5 (d5 x0))) x0) = (d5 (d5 x0))))
  have e814 : ∀ (x0 : M), (op (d5 (d5 x0)) x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e810 x0).symm) : (op (d5 (d5 x0)) x0) = (op (d3 x0 x0) x0)).trans ((e515 x0) : (op (d3 x0 x0) x0) = (d4 x0)))
  have e825 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 (d5 x0)) := fun x0 x1 => (((e309 x0 x1).symm : (op x0 (op x1 x1)) = (d3 x0 x0)).trans ((e810 x0) : (d3 x0 x0) = (d5 (d5 x0))))
  have e830 : ∀ (x0 : M), (d5 (d5 (d5 (d5 x0)))) = (d4 x0) := fun x0 => (((((((congrArg (fun (h : M) => (d5 (d5 h))) (e767 (d5 x0) x0).symm) : (d5 (d5 (d5 (d5 x0)))) = (d5 (d5 (d2 (d5 x0) x0)))).trans ((congrArg (fun (h : M) => (d5 (d5 h))) (e54 x0 (d5 x0)).symm) : (d5 (d5 (d2 (d5 x0) x0))) = (d5 (d5 (op (op x0 x0) (d5 x0)))))).trans ((congrArg (fun (h : M) => (d5 (d5 (op (op x0 x0) h)))) (e767 x0 x0).symm) : (d5 (d5 (op (op x0 x0) (d5 x0)))) = (d5 (d5 (op (op x0 x0) (d2 x0 x0)))))).trans ((congrArg (fun (h : M) => (d5 (d5 (op (op x0 x0) h)))) (e54 x0 x0).symm) : (d5 (d5 (op (op x0 x0) (d2 x0 x0)))) = (d5 (d5 (op (op x0 x0) (op (op x0 x0) x0)))))).trans ((e825 (op (op x0 x0) (op (op x0 x0) x0)) x0).symm : (d5 (d5 (op (op x0 x0) (op (op x0 x0) x0)))) = (op (op (op x0 x0) (op (op x0 x0) x0)) (op x0 x0)))).trans ((e532 (op x0 x0) x0) : (op (op (op x0 x0) (op (op x0 x0) x0)) (op x0 x0)) = (d4 x0)))
  have e831 : ∀ (x0 : M), (d5 (d5 (d5 x0))) = (d4 (d4 x0)) := fun x0 => (((e748 (d5 (d5 (d5 x0)))).symm : (d5 (d5 (d5 x0))) = (d4 (d5 (d5 (d5 (d5 x0)))))).trans ((congrArg (fun (h : M) => (d4 h)) (e830 x0)) : (d4 (d5 (d5 (d5 (d5 x0))))) = (d4 (d4 x0))))
  have e845 : ∀ (x0 : M), (op (d4 (d4 x0)) (d5 x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op h (d5 x0))) (e831 x0).symm) : (op (d4 (d4 x0)) (d5 x0)) = (op (d5 (d5 (d5 x0))) (d5 x0))).trans ((e814 (d5 x0)) : (op (d5 (d5 (d5 x0))) (d5 x0)) = (d4 (d5 x0)))).trans ((e748 x0) : (d4 (d5 x0)) = x0))
  have e857 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((((((e679 x0).symm : (op x0 x0) = (op (d4 x0) (d4 x0))).trans ((e679 (d4 x0)).symm : (op (d4 x0) (d4 x0)) = (op (d4 (d4 x0)) (d4 (d4 x0))))).trans ((congrArg (fun (h : M) => (op h (d4 (d4 x0)))) (e627 x0).symm) : (op (d4 (d4 x0)) (d4 (d4 x0))) = (op (op (d4 (d4 x0)) x0) (d4 (d4 x0))))).trans ((congrArg (fun (h : M) => (op (op (d4 (d4 x0)) h) (d4 (d4 x0)))) (e845 x0).symm) : (op (op (d4 (d4 x0)) x0) (d4 (d4 x0))) = (op (op (d4 (d4 x0)) (op (d4 (d4 x0)) (d5 x0))) (d4 (d4 x0))))).trans ((e532 (d4 (d4 x0)) (d5 x0)) : (op (op (d4 (d4 x0)) (op (d4 (d4 x0)) (d5 x0))) (d4 (d4 x0))) = (d4 (d5 x0)))).trans ((e748 x0) : (d4 (d5 x0)) = x0))
  have e863 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e857 x0).symm : x0 = (op x0 x0)).trans ((e229 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e857 x1) : (op x1 x1) = x1))
  intro ua ub
  exact (e863 ua ua).symm.trans (e863 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x2) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x1 x2) x3)) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x1 x2) x3)) (op (op x0 x1) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x0 x1) x2)) (op (op x3 x0) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x0 x1) x2)) (op (op x3 x0) x3)) x0) = x3)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op c910 (op (op c910 c900) c900)) (op (op c900 c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c910 c900) c900)) h) c910)) s2_4) : (op (op (op c910 (op (op c910 c900) c900)) (op (op c900 c910) c900)) c910) = (op (op (op c910 (op (op c910 c900) c900)) (op (op c901 c910) c901)) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op c910 (op (op c910 c900) c900)) (op (op c901 c910) c901)) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x0 x1) x2)) (op (op x3 x0) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x0 x1) x2)) (op (op x3 x0) x3)) x0) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
    have s4_8 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s4_14 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x0 x1) x2)) x3) x0) = (i1 x3 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 x1) x2)) h) x0)) (s4_6 x3 x0).symm) : (op (op (op x0 (op (op x0 x1) x2)) x3) x0) = (op (op (op x0 (op (op x0 x1) x2)) (op (op (i1 x3 x0) x0) (i1 x3 x0))) x0)).trans ((s4_5 x0 x1 x2 (i1 x3 x0)) : (op (op (op x0 (op (op x0 x1) x2)) (op (op (i1 x3 x0) x0) (i1 x3 x0))) x0) = (i1 x3 x0)))
    have s4_20 : ∀ (x0 x1 x2 : M), (op (op (op (i1 x0 x1) x0) x2) (i1 x0 x1)) = (i1 x2 (i1 x0 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (i1 x0 x1) h) x2) (i1 x0 x1))) (s4_6 x0 x1).symm) : (op (op (op (i1 x0 x1) x0) x2) (i1 x0 x1)) = (op (op (op (i1 x0 x1) (op (op (i1 x0 x1) x1) (i1 x0 x1))) x2) (i1 x0 x1))).trans ((s4_14 (i1 x0 x1) x1 (i1 x0 x1) x2) : (op (op (op (i1 x0 x1) (op (op (i1 x0 x1) x1) (i1 x0 x1))) x2) (i1 x0 x1)) = (i1 x2 (i1 x0 x1))))
    have s4_28 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (i1 x0 x1) x0) (i1 x2 (i1 x0 x1))) x3) (op (i1 x0 x1) x0)) = (i1 x3 (op (i1 x0 x1) x0)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (i1 x0 x1) x0) h) x3) (op (i1 x0 x1) x0))) (s4_20 x0 x1 x2).symm) : (op (op (op (op (i1 x0 x1) x0) (i1 x2 (i1 x0 x1))) x3) (op (i1 x0 x1) x0)) = (op (op (op (op (i1 x0 x1) x0) (op (op (op (i1 x0 x1) x0) x2) (i1 x0 x1))) x3) (op (i1 x0 x1) x0))).trans ((s4_14 (op (i1 x0 x1) x0) x2 (i1 x0 x1) x3) : (op (op (op (op (i1 x0 x1) x0) (op (op (op (i1 x0 x1) x0) x2) (i1 x0 x1))) x3) (op (i1 x0 x1) x0)) = (i1 x3 (op (i1 x0 x1) x0))))
    have s4_66 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (i1 x0 x1) x0) x2) x3) (op (i1 x0 x1) x0)) = (i1 x3 (op (i1 x0 x1) x0)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (i1 x0 x1) x0) h) x3) (op (i1 x0 x1) x0))) (s4_7 x2 (i1 x0 x1)).symm) : (op (op (op (op (i1 x0 x1) x0) x2) x3) (op (i1 x0 x1) x0)) = (op (op (op (op (i1 x0 x1) x0) (i1 (op (op x2 (i1 x0 x1)) x2) (i1 x0 x1))) x3) (op (i1 x0 x1) x0))).trans ((s4_28 x0 x1 (op (op x2 (i1 x0 x1)) x2) x3) : (op (op (op (op (i1 x0 x1) x0) (i1 (op (op x2 (i1 x0 x1)) x2) (i1 x0 x1))) x3) (op (i1 x0 x1) x0)) = (i1 x3 (op (i1 x0 x1) x0))))
    have s4_73 : ∀ (x0 x1 : M), (op (op x0 x1) (op (i1 x0 x0) x0)) = (i1 x1 (op (i1 x0 x0) x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op (i1 x0 x0) x0))) (s4_6 x0 x0).symm) : (op (op x0 x1) (op (i1 x0 x0) x0)) = (op (op (op (op (i1 x0 x0) x0) (i1 x0 x0)) x1) (op (i1 x0 x0) x0))).trans ((s4_66 x0 x0 (i1 x0 x0) x1) : (op (op (op (op (i1 x0 x0) x0) (i1 x0 x0)) x1) (op (i1 x0 x0) x0)) = (i1 x1 (op (i1 x0 x0) x0))))
    have s4_84 : ∀ (x0 x1 x2 : M), (op (op (op x0 (i1 x1 (op (i1 x0 x0) x0))) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x2) x0)) (s4_73 x0 x1).symm) : (op (op (op x0 (i1 x1 (op (i1 x0 x0) x0))) x2) x0) = (op (op (op x0 (op (op x0 x1) (op (i1 x0 x0) x0))) x2) x0)).trans ((s4_14 x0 x1 (op (i1 x0 x0) x0) x2) : (op (op (op x0 (op (op x0 x1) (op (i1 x0 x0) x0))) x2) x0) = (i1 x2 x0)))
    have s4_96 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x2) x0)) (s4_7 x1 (op (i1 x0 x0) x0)).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 (i1 (op (op x1 (op (i1 x0 x0) x0)) x1) (op (i1 x0 x0) x0))) x2) x0)).trans ((s4_84 x0 (op (op x1 (op (i1 x0 x0) x0)) x1) x2) : (op (op (op x0 (i1 (op (op x1 (op (i1 x0 x0) x0)) x1) (op (i1 x0 x0) x0))) x2) x0) = (i1 x2 x0)))
    have s4_107 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_96 c910 c911 c900).symm : (i1 c900 c910) = (op (op (op c910 c911) c900) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s4_8) : (op (op (op c910 c911) c900) c910) = (op (op (op c910 c911) c901) c910))).trans ((s4_96 c910 c911 c901) : (op (op (op c910 c911) c901) c910) = (i1 c901 c910)))
    have s4_117 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (op (i1 c900 c910) c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (i1 c900 c910))) s4_107) : (op (op (i1 c900 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) c910) h)) s4_107) : (op (op (i1 c901 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c901 c910)))).trans ((s4_6 c901 c910) : (op (op (i1 c901 c910) c910) (i1 c901 c910)) = c901))
    exact (s4_117 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i2 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x1 x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x1 x2) x0) x1 x2) x0 (e4 x1 x2 (op (op x1 x2) x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x0 x1) x2)) (op (op x3 x0) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x0 x1) x2)) (op (op x3 x0) x3)) x0) = x3)
  have e7 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i2 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e4 x0 x1 x2) : (op (op x0 x1) (i2 x2 x0 x1)) = x2)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op x0 x1) x2) x0 x1) = x2)
  have e14 : ∀ (x0 x1 x2 x3 : M), (op x0 (i2 x1 (op x2 x3) (i2 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i2 x1 (op x2 x3) (i2 x0 x2 x3)))) (e9 x2 x3 x0).symm) : (op x0 (i2 x1 (op x2 x3) (i2 x0 x2 x3))) = (op (op (op x2 x3) (i2 x0 x2 x3)) (i2 x1 (op x2 x3) (i2 x0 x2 x3)))).trans ((e9 (op x2 x3) (i2 x0 x2 x3) x1) : (op (op (op x2 x3) (i2 x0 x2 x3)) (i2 x1 (op x2 x3) (i2 x0 x2 x3))) = x1))
  have e19 : ∀ (x0 x1 : M), (i2 x0 (i1 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 x0 x1) x1)) (e7 x0 x1).symm) : (i2 x0 (i1 x0 x1) x1) = (i2 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1) x1)).trans ((e10 (i1 x0 x1) x1 (i1 x0 x1)) : (i2 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1) x1) = (i1 x0 x1)))
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i2 x0 (op x0 x0) (i2 x1 x0 x0)) := ⟨fun x0 x1 => (i2 x0 (op x0 x0) (i2 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e22 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (i2 x1 (op x1 x1) (i2 x0 x1 x1)))).trans ((e14 x0 x1 x1 x1) : (op x0 (i2 x1 (op x1 x1) (i2 x0 x1 x1))) = x1))
  have e35 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (i2 x0 x1 x2) := fun x0 x1 x2 => (((e10 x1 x2 (d1 x0 (op x1 x2))).symm : (d1 x0 (op x1 x2)) = (i2 (op (op x1 x2) (d1 x0 (op x1 x2))) x1 x2)).trans ((congrArg (fun (h : M) => (i2 h x1 x2)) (e24 (op x1 x2) x0)) : (i2 (op (op x1 x2) (d1 x0 (op x1 x2))) x1 x2) = (i2 x0 x1 x2)))
  have e80 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x2 x0) x2)) x0)) (e9 x0 x0 x1).symm) : (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = (op (op (op x0 (op (op x0 x0) (i2 x1 x0 x0))) (op (op x2 x0) x2)) x0)).trans ((e6 x0 x0 (i2 x1 x0 x0) x2) : (op (op (op x0 (op (op x0 x0) (i2 x1 x0 x0))) (op (op x2 x0) x2)) x0) = x2))
  have e111 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e7 x2 x0).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0)).trans ((e80 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0) = (i1 x2 x0)))
  have e151 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x2)) (e24 x2 x0).symm) : (op (op x0 x1) x2) = (op (op (op x2 (d1 x0 x2)) x1) x2)).trans ((e111 x2 (d1 x0 x2) x1) : (op (op (op x2 (d1 x0 x2)) x1) x2) = (i1 x1 x2)))
  have e163 : ∀ (x0 x1 x2 : M), (i1 x0 (i2 x1 x2 x0)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 x0 h)) (e35 x1 x2 x0).symm) : (i1 x0 (i2 x1 x2 x0)) = (i1 x0 (d1 x1 (op x2 x0)))).trans ((e151 x2 x0 (d1 x1 (op x2 x0))).symm : (i1 x0 (d1 x1 (op x2 x0))) = (op (op x2 x0) (d1 x1 (op x2 x0))))).trans ((e24 (op x2 x0) x1) : (op (op x2 x0) (d1 x1 (op x2 x0))) = x1))
  have e172 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e151 x0 x0 x1).symm) : (op (i1 x0 x1) x2) = (op (op (op x0 x0) x1) x2)).trans ((e151 (op x0 x0) x1 x2) : (op (op (op x0 x0) x1) x2) = (i1 x1 x2)))
  have e174 : ∀ (x0 x1 : M), (i1 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e19 x1 x0).symm) : (i1 x0 (i1 x1 x0)) = (i1 x0 (i2 x1 (i1 x1 x0) x0))).trans ((e163 x0 x1 (i1 x1 x0)) : (i1 x0 (i2 x1 (i1 x1 x0) x0)) = x1))
  have e180 : ∀ (x0 x2 : M), (i1 (i1 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(i1 h x0), (e174 x0 h)⟩) (i1 (i1 x0 x2) x0) x2 (e174 x0 (i1 x0 x2))
  have e181 : ∀ (x0 x1 : M), (i1 (i1 x0 x1) x0) = x1 := fun x0 x1 => ((e180 x0 x1) : (i1 (i1 x0 x1) x0) = x1)
  have e232 : ∀ (x0 x1 x2 : M), (op x0 x1) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e181 x2 x0).symm) : (op x0 x1) = (op (i1 (i1 x2 x0) x2) x1)).trans ((e172 (i1 x2 x0) x2 x1) : (op (i1 (i1 x2 x0) x2) x1) = (i1 x2 x1)))
  have e243 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 x0 h)) (e232 x1 x0 x2)) : (i1 x0 (op x1 x0)) = (i1 x0 (i1 x2 x0))).trans ((e174 x0 x2) : (i1 x0 (i1 x2 x0)) = x2))
  intro ua ub
  exact (e243 ua ua ua).symm.trans (e243 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x1 x2) x3)) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

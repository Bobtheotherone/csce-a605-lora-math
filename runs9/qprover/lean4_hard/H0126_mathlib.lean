import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x2)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x1)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x1)) = x2)
    have s2_4 : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) := (hyp : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op (op c910 c911) c910) c900) (op c910 c900)) (op c910 c911))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) (op c910 c911))) s2_4) : (op (op (op (op (op c910 c911) c910) c900) (op c910 c900)) (op c910 c911)) = (op (op (op (op (op c910 c911) c910) c901) (op c910 c900)) (op c910 c911)))).trans ((s2_3 c910 c911 c901 c900) : (op (op (op (op (op c910 c911) c910) c901) (op c910 c900)) (op c910 c911)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x2) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x2) x1) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x1)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x1)) = x2)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op (op x0 x1) x0) (i1 x2 x0 x1)) = x2)
    have s4_8 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s4_17 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x2)) (op x1 x3)) = (i1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) (op x1 x3))) (s4_6 x1 x3 x0).symm) : (op (op x0 (op x1 x2)) (op x1 x3)) = (op (op (op (op (op x1 x3) x1) (i1 x0 x1 x3)) (op x1 x2)) (op x1 x3))).trans ((s4_5 x1 x3 (i1 x0 x1 x3) x2) : (op (op (op (op (op x1 x3) x1) (i1 x0 x1 x3)) (op x1 x2)) (op x1 x3)) = (i1 x0 x1 x3)))
    have s4_25 : ∀ (x0 : M), (i1 c900 c910 x0) = (i1 c901 c910 x0) := fun x0 => ((((s4_17 c900 c910 c900 x0).symm : (i1 c900 c910 x0) = (op (op c900 (op c910 c900)) (op c910 x0))).trans ((congrArg (fun (h : M) => (op h (op c910 x0))) s4_8) : (op (op c900 (op c910 c900)) (op c910 x0)) = (op (op c901 (op c910 c901)) (op c910 x0)))).trans ((s4_17 c901 c910 c901 x0) : (op (op c901 (op c910 c901)) (op c910 x0)) = (i1 c901 c910 x0)))
    have s4_40 : c900 = c901 := ((((s4_6 c910 c900 c900).symm : c900 = (op (op (op c910 c900) c910) (i1 c900 c910 c900))).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) c910) h)) (s4_25 c900)) : (op (op (op c910 c900) c910) (i1 c900 c910 c900)) = (op (op (op c910 c900) c910) (i1 c901 c910 c900)))).trans ((s4_6 c910 c900 c901) : (op (op (op c910 c900) c910) (i1 c901 c910 c900)) = c901))
    exact (s4_40 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x0)) x1) x0 (e4 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x1)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 x1)) = x2)
  have e8 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0)
  have e17 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) h), (e8 x0 x1 h)⟩) (op (op (op x0 x1) x0) (i1 x3 x0 x1)) x3 (e8 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e19 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e18 x2 x0 x1).symm : (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1))
  have e20 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e18 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x2) x1) x0) x1 x2)).trans ((e8 x1 x2 x0) : (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0))
  have e21 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e18 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 x2) x1) (i1 x0 x1 x2))).trans ((e17 x1 x2 x0) : (op (op (op x1 x2) x1) (i1 x0 x1 x2)) = x0))
  have e45 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 x2)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) (op x1 x2))) (e19 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 x2)) = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x2))).trans ((e6 x1 x2 x0 x3) : (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x2)) = x0))
  have e46 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 (op x1 x2)) x1 x2) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x2))) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 x3)), (e45 h x1 x2 x3)⟩) (op (d1 (op x4 (op x1 x2)) x1 x2) (op x1 x3)) x4 (e45 (op x4 (op x1 x2)) x1 x2 x3)
  obtain ⟨d2, e47⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (d1 x0 x1 x2) (op x1 x0)) := ⟨fun x0 x1 x2 => (op (d1 x0 x1 x2) (op x1 x0)), fun x0 x1 x2 => rfl⟩
  have e48 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) (op x1 x0)) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e47 x0 x1 x2).symm : (op (d1 x0 x1 x2) (op x1 x0)) = (d2 x0 x1 x2))
  have e49 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e47 x0 x1 x2)) : (op (d2 x0 x1 x2) (op x1 x2)) = (op (op (d1 x0 x1 x2) (op x1 x0)) (op x1 x2))).trans ((e45 x0 x1 x2 x0) : (op (op (d1 x0 x1 x2) (op x1 x0)) (op x1 x2)) = x0))
  have e51 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 (op x1 x2)) x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((e46 x1 x2 x3 x0) : (op (d1 (op x0 (op x1 x2)) x1 x2) (op x1 x3)) = x0)
  have e52 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 x3)) (op x1 x2)) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) (op x1 x2))) (fun (h : M) => ⟨(d1 h x1 x2), (e45 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 x3)) (op x1 x2)) x1 x2) x4 (e45 (op (op x4 (op x1 x3)) (op x1 x2)) x1 x2 x3)
  have e53 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 x2)) (op x1 x3)) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e52 x1 x3 x2 x0) : (d1 (op (op x0 (op x1 x2)) (op x1 x3)) x1 x3) = x0)
  have e155 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e53 x0 x1 x3 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (op (op x0 (op x1 x3)) (op x1 x0)) x1 x0) (op x1 x2))).trans ((e51 (op x0 (op x1 x3)) x1 x0 x2) : (op (d1 (op (op x0 (op x1 x3)) (op x1 x0)) x1 x0) (op x1 x2)) = (op x0 (op x1 x3))))
  have e157 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1)) (e155 x0 x1 x0 x2).symm) : (i2 (op x0 (op x1 x2)) x1) = (i2 (op x0 (op x1 x0)) x1)).trans ((e10 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0))
  have e160 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (i2 x1 x2) x3)) = (op x0 x1) := fun x0 x1 x2 x3 => (((e155 x0 (i2 x1 x2) (op x2 (i2 x1 x2)) x3).symm : (op x0 (op (i2 x1 x2) x3)) = (op x0 (op (i2 x1 x2) (op x2 (i2 x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e9 x1 x2)) : (op x0 (op (i2 x1 x2) (op x2 (i2 x1 x2)))) = (op x0 x1)))
  have e195 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (i2 x0 x1) := fun x0 x1 x2 => (((e157 (d2 x0 x1 x2) x1 x2).symm : (d2 x0 x1 x2) = (i2 (op (d2 x0 x1 x2) (op x1 x2)) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e49 x0 x1 x2)) : (i2 (op (d2 x0 x1 x2) (op x1 x2)) x1) = (i2 x0 x1)))
  have e197 : ∀ (x0 x1 x2 : M), (i2 (d2 x0 x1 x2) x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1)) (e48 x0 x1 x2).symm) : (i2 (d2 x0 x1 x2) x1) = (i2 (op (d1 x0 x1 x2) (op x1 x0)) x1)).trans ((e157 (d1 x0 x1 x2) x1 x0) : (i2 (op (d1 x0 x1 x2) (op x1 x0)) x1) = (d1 x0 x1 x2)))
  have e246 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 (i2 x1 x2) x3) x1) x1) = x0 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op h x1)) (e160 (d1 x0 (i2 x1 x2) x3) x1 x2 x0).symm) : (op (op (d1 x0 (i2 x1 x2) x3) x1) x1) = (op (op (d1 x0 (i2 x1 x2) x3) (op (i2 x1 x2) x0)) x1)).trans ((e160 (op (d1 x0 (i2 x1 x2) x3) (op (i2 x1 x2) x0)) x1 x2 x3).symm : (op (op (d1 x0 (i2 x1 x2) x3) (op (i2 x1 x2) x0)) x1) = (op (op (d1 x0 (i2 x1 x2) x3) (op (i2 x1 x2) x0)) (op (i2 x1 x2) x3)))).trans ((e45 x0 (i2 x1 x2) x3 x0) : (op (op (d1 x0 (i2 x1 x2) x3) (op (i2 x1 x2) x0)) (op (i2 x1 x2) x3)) = x0))
  have e291 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (i2 (i2 x0 x1) x1) := fun x0 x1 x2 => (((e197 x0 x1 x2).symm : (d1 x0 x1 x2) = (i2 (d2 x0 x1 x2) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e195 x0 x1 x2)) : (i2 (d2 x0 x1 x2) x1) = (i2 (i2 x0 x1) x1)))
  have e292 : ∀ (x0 x1 x2 : M), (i1 (i2 (i2 x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e291 x0 x1 x2).symm) : (i1 (i2 (i2 x0 x1) x1) x1 x2) = (i1 (d1 x0 x1 x2) x1 x2)).trans ((e20 x0 x1 x2) : (i1 (d1 x0 x1 x2) x1 x2) = x0))
  have e308 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e291 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (i2 (i2 x0 x1) x1) x1 x3)).trans ((e292 x0 x1 x3) : (i1 (i2 (i2 x0 x1) x1) x1 x3) = x0))
  have e347 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e308 x0 x1 x3 x2).symm) : (d1 x0 x1 x2) = (d1 (i1 (d1 x0 x1 x3) x1 x2) x1 x2)).trans ((e21 (d1 x0 x1 x3) x1 x2) : (d1 (i1 (d1 x0 x1 x3) x1 x2) x1 x2) = (d1 x0 x1 x3)))
  have e441 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 x1) x1) (i2 x1 x2) x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h (i2 x1 x2) x3), (e246 h x1 x2 x3)⟩) (d1 (op (op x4 x1) x1) (i2 x1 x2) x3) x4 (e246 (op (op x4 x1) x1) x1 x2 x3)
  obtain ⟨d5, e442⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 (i2 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (i2 x1 x0) x0), fun x0 x1 => rfl⟩
  have e445 : ∀ (x0 x1 : M), (d5 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e442 (op (op x0 x1) x1) x1) : (d5 (op (op x0 x1) x1) x1) = (d1 (op (op x0 x1) x1) (i2 x1 (op (op x0 x1) x1)) (op (op x0 x1) x1))).trans ((e441 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (d1 (op (op x0 x1) x1) (i2 x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) = x0))
  have e486 : ∀ (x0 x1 : M), (d5 (d1 x0 x0 x1) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x0)) (e19 x0 x1 x0).symm) : (d5 (d1 x0 x0 x1) x0) = (d5 (op (op (op x0 x1) x0) x0) x0)).trans ((e445 (op x0 x1) x0) : (d5 (op (op (op x0 x1) x0) x0) x0) = (op x0 x1)))
  have e604 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e486 x0 x1).symm : (op x0 x1) = (d5 (d1 x0 x0 x1) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e347 x0 x0 x2 x1).symm) : (d5 (d1 x0 x0 x1) x0) = (d5 (d1 x0 x0 x2) x0))).trans ((e486 x0 x2) : (d5 (d1 x0 x0 x2) x0) = (op x0 x2)))
  have e606 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x3 x1 x2) := fun x0 x1 x2 x3 => ((((e19 x1 x2 x0).symm : (d1 x0 x1 x2) = (op (op (op x1 x2) x1) x0)).trans ((e604 (op (op x1 x2) x1) x0 x3) : (op (op (op x1 x2) x1) x0) = (op (op (op x1 x2) x1) x3))).trans ((e19 x1 x2 x3) : (op (op (op x1 x2) x1) x3) = (d1 x3 x1 x2)))
  have e693 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e308 x0 x0 x0 x0).symm : x0 = (i1 (d1 x0 x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e606 x1 x0 x0 x0).symm) : (i1 (d1 x0 x0 x0) x0 x0) = (i1 (d1 x1 x0 x0) x0 x0))).trans ((e308 x1 x0 x0 x0) : (i1 (d1 x1 x0 x0) x0 x0) = x1))
  intro ua ub
  exact (e693 ua ua).symm.trans (e693 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

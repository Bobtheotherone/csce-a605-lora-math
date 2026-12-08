import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op (op x0 x0) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op (op x0 x0) x0)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0) x0) = x2)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 c900) c900) (op (op c900 c900) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 c900) c900) h) c900) c900)) s2_4) : (op (op (op (op (op c900 c900) c900) (op (op c900 c900) c900)) c900) c900) = (op (op (op (op (op c900 c900) c900) (op (op c901 c901) c901)) c900) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op (op c900 c900) c900) (op (op c901 c901) c901)) c900) c900) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => j2 (i1 (op (op x0 x0) x0)) x0 (e2 (op (op x0 x0) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) (op (op c900 c900) c900)) = (op (op (op c910 c911) c910) (op (op c901 c901) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s4_7 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op (op x0 x0) x0)) = x0)
    have s4_8 : (op (op (op c910 c911) c910) (op (op c900 c900) c900)) = (op (op (op c910 c911) c910) (op (op c901 c901) c901)) := (hyp : (op (op (op c910 c911) c910) (op (op c900 c900) c900)) = (op (op (op c910 c911) c910) (op (op c901 c901) c901)))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x0) h) x0) x0)) (s4_6 x2).symm) : (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (op (op (op (op (op x0 x1) x0) (op (op (i1 x2) (i1 x2)) (i1 x2))) x0) x0)).trans ((s4_5 x0 x1 (i1 x2)) : (op (op (op (op (op x0 x1) x0) (op (op (i1 x2) (i1 x2)) (i1 x2))) x0) x0) = (i1 x2)))
    have s4_25 : c900 = c901 := ((((((s4_7 c900).symm : c900 = (i1 (op (op c900 c900) c900))).trans ((s4_11 c910 c911 (op (op c900 c900) c900)).symm : (i1 (op (op c900 c900) c900)) = (op (op (op (op (op c910 c911) c910) (op (op c900 c900) c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s4_8) : (op (op (op (op (op c910 c911) c910) (op (op c900 c900) c900)) c910) c910) = (op (op (op (op (op c910 c911) c910) (op (op c901 c901) c901)) c910) c910))).trans ((s4_11 c910 c911 (op (op c901 c901) c901)) : (op (op (op (op (op c910 c911) c910) (op (op c901 c901) c901)) c910) c910) = (i1 (op (op c901 c901) c901)))).trans ((s4_7 c901) : (i1 (op (op c901 c901) c901)) = c901))
    exact (s4_25 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) (op (op x0 x0) x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) (op (op x0 x0) x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x1 x2) x1) (op (op x0 x0) x0)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op (op x1 x2) x1) (op (op x0 x0) x0)) x1 x2) x0 (e4 x1 x2 (op (op (op x1 x2) x1) (op (op x0 x0) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0) x0) = x2)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0 x1) = x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x0 x1) x0) (d1 x2)) x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op (op x0 x1) x0) h) x0 x1)) (e13 x2).symm) : (i2 (op (op (op x0 x1) x0) (d1 x2)) x0 x1) = (i2 (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0 x1)).trans ((e10 x0 x1 x2) : (i2 (op (op (op x0 x1) x0) (op (op x2 x2) x2)) x0 x1) = x2))
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op (op x1 x2) x1) (d1 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) (d1 x0)), fun x0 x1 x2 => rfl⟩
  have e21 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (d1 x2)) = (d2 x2 x0 x1) := fun x0 x1 x2 => ((e20 x2 x0 x1).symm : (op (op (op x0 x1) x0) (d1 x2)) = (d2 x2 x0 x1))
  have e22 : ∀ (x0 x1 x2 : M), (i2 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 x2)) (e20 x0 x1 x2)) : (i2 (d2 x0 x1 x2) x1 x2) = (i2 (op (op (op x1 x2) x1) (d1 x0)) x1 x2)).trans ((e18 x1 x2 x0) : (i2 (op (op (op x1 x2) x1) (d1 x0)) x1 x2) = x0))
  have e25 : ∀ (x0 x1 x3 : M), (d1 (i2 (op (op (op x0 x1) x0) x3) x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 (op (op (op x0 x1) x0) h) x0 x1)) (fun (h : M) => ⟨(d1 h), (e18 x0 x1 h)⟩) (d1 (i2 (op (op (op x0 x1) x0) x3) x0 x1)) x3 (e18 x0 x1 (i2 (op (op (op x0 x1) x0) x3) x0 x1))
  have e26 : ∀ (x0 x1 x2 : M), (d1 (i2 (op (op (op x0 x1) x0) x2) x0 x1)) = x2 := fun x0 x1 x2 => ((e25 x0 x1 x2) : (d1 (i2 (op (op (op x0 x1) x0) x2) x0 x1)) = x2)
  have e28 : ∀ (x0 x1 : M), (i2 (op (d1 x0) (d1 x1)) x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h (d1 x1)) x0 x0)) (e13 x0).symm) : (i2 (op (d1 x0) (d1 x1)) x0 x0) = (i2 (op (op (op x0 x0) x0) (d1 x1)) x0 x0)).trans ((e18 x0 x0 x1) : (i2 (op (op (op x0 x0) x0) (d1 x1)) x0 x0) = x1))
  have e36 : ∀ (x0 x1 x3 : M), (i2 (op (op (op x0 x1) x0) (d1 x3)) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h)) (fun (h : M) => ⟨(i2 (op (op (op x0 x1) x0) h) x0 x1), (e26 x0 x1 h)⟩) (i2 (op (op (op x0 x1) x0) (d1 x3)) x0 x1) x3 (e26 x0 x1 (d1 x3))
  obtain ⟨d3, e37⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i2 (op (op (op x0 x0) x0) x0) x0 x0) := ⟨fun x0 => (i2 (op (op (op x0 x0) x0) x0) x0 x0), fun x0 => rfl⟩
  have e39 : ∀ (x0 : M), (d1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e37 x0)) : (d1 (d3 x0)) = (d1 (i2 (op (op (op x0 x0) x0) x0) x0 x0))).trans ((e26 x0 x0 x0) : (d1 (i2 (op (op (op x0 x0) x0) x0) x0 x0)) = x0))
  have e40 : ∀ (x0 : M), (d3 (d1 x0)) = x0 := fun x0 => (((e37 (d1 x0)) : (d3 (d1 x0)) = (i2 (op (op (op (d1 x0) (d1 x0)) (d1 x0)) (d1 x0)) (d1 x0) (d1 x0))).trans ((e36 (d1 x0) (d1 x0) x0) : (i2 (op (op (op (d1 x0) (d1 x0)) (d1 x0)) (d1 x0)) (d1 x0) (d1 x0)) = x0))
  have e53 : ∀ (x0 x2 : M), (op (d1 x0) (d1 (i2 x2 x0 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 h x0 x0)) (fun (h : M) => ⟨(op (d1 x0) (d1 h)), (e28 x0 h)⟩) (op (d1 x0) (d1 (i2 x2 x0 x0))) x2 (e28 x0 (i2 x2 x0 x0))
  have e54 : ∀ (x0 x1 : M), (op (d1 x0) (d1 (i2 x1 x0 x0))) = x1 := fun x0 x1 => ((e53 x0 x1) : (op (d1 x0) (d1 (i2 x1 x0 x0))) = x1)
  have e64 : ∀ (x0 x1 : M), (op x0 (d1 (i2 x1 (d3 x0) (d3 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 (i2 x1 (d3 x0) (d3 x0))))) (e39 x0).symm) : (op x0 (d1 (i2 x1 (d3 x0) (d3 x0)))) = (op (d1 (d3 x0)) (d1 (i2 x1 (d3 x0) (d3 x0))))).trans ((e54 (d3 x0) x1) : (op (d1 (d3 x0)) (d1 (i2 x1 (d3 x0) (d3 x0)))) = x1))
  obtain ⟨d4, e89⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i2 x0 (d3 x1) (d3 x1)) := ⟨fun x0 x1 => (i2 x0 (d3 x1) (d3 x1)), fun x0 x1 => rfl⟩
  have e90 : ∀ (x0 x1 : M), (i2 x0 (d3 x1) (d3 x1)) = (d4 x0 x1) := fun x0 x1 => ((e89 x0 x1).symm : (i2 x0 (d3 x1) (d3 x1)) = (d4 x0 x1))
  have e91 : ∀ (x0 x1 : M), (op x0 (d1 (d4 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 h))) (e89 x1 x0)) : (op x0 (d1 (d4 x1 x0))) = (op x0 (d1 (i2 x1 (d3 x0) (d3 x0))))).trans ((e64 x0 x1) : (op x0 (d1 (i2 x1 (d3 x0) (d3 x0)))) = x1))
  have e100 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 (op (op x1 x2) x1)) x1 x2) = x0 := fun x0 x1 x2 => (((e21 x1 x2 (d4 x0 (op (op x1 x2) x1))).symm : (d2 (d4 x0 (op (op x1 x2) x1)) x1 x2) = (op (op (op x1 x2) x1) (d1 (d4 x0 (op (op x1 x2) x1))))).trans ((e91 (op (op x1 x2) x1) x0) : (op (op (op x1 x2) x1) (d1 (d4 x0 (op (op x1 x2) x1)))) = x0))
  have e112 : ∀ (x0 x1 : M), (d4 (d2 x0 (d3 x1) (d3 x1)) x1) = x0 := fun x0 x1 => (((e90 (d2 x0 (d3 x1) (d3 x1)) x1).symm : (d4 (d2 x0 (d3 x1) (d3 x1)) x1) = (i2 (d2 x0 (d3 x1) (d3 x1)) (d3 x1) (d3 x1))).trans ((e22 x0 (d3 x1) (d3 x1)) : (i2 (d2 x0 (d3 x1) (d3 x1)) (d3 x1) (d3 x1)) = x0))
  have e136 : ∀ (x1 x2 : M), (d2 (d4 x2 x1) (d3 x1) (d3 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d4 h x1)) (fun (h : M) => ⟨(d2 h (d3 x1) (d3 x1)), (e112 h x1)⟩) (d2 (d4 x2 x1) (d3 x1) (d3 x1)) x2 (e112 (d4 x2 x1) x1)
  obtain ⟨d5, e137⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 x0 (d3 x1) (d3 x1)) := ⟨fun x0 x1 => (d2 x0 (d3 x1) (d3 x1)), fun x0 x1 => rfl⟩
  have e139 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e137 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (d2 x0 (d3 x1) (d3 x1)) x1)).trans ((e112 x0 x1) : (d4 (d2 x0 (d3 x1) (d3 x1)) x1) = x0))
  have e140 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e137 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (d2 (d4 x0 x1) (d3 x1) (d3 x1))).trans ((e136 x1 x0) : (d2 (d4 x0 x1) (d3 x1) (d3 x1)) = x0))
  have e142 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 h))) (e139 x1 x0).symm) : (op x0 (d1 x1)) = (op x0 (d1 (d4 (d5 x1 x0) x0)))).trans ((e91 x0 (d5 x1 x0)) : (op x0 (d1 (d4 (d5 x1 x0) x0))) = (d5 x1 x0)))
  have e147 : ∀ (x0 : M), (d5 x0 (d5 x0 (d1 x0))) = (d1 (d1 x0)) := fun x0 => ((((congrArg (fun (h : M) => (d5 x0 h)) (e142 (d1 x0) x0).symm) : (d5 x0 (d5 x0 (d1 x0))) = (d5 x0 (op (d1 x0) (d1 x0)))).trans ((e142 (op (d1 x0) (d1 x0)) x0).symm : (d5 x0 (op (d1 x0) (d1 x0))) = (op (op (d1 x0) (d1 x0)) (d1 x0)))).trans ((e13 (d1 x0)) : (op (op (d1 x0) (d1 x0)) (d1 x0)) = (d1 (d1 x0))))
  have e159 : ∀ (x1 x2 x3 : M), (d4 (d2 x3 x1 x2) (op (op x1 x2) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x1 x2)) (fun (h : M) => ⟨(d4 h (op (op x1 x2) x1)), (e100 h x1 x2)⟩) (d4 (d2 x3 x1 x2) (op (op x1 x2) x1)) x3 (e100 (d2 x3 x1 x2) x1 x2)
  obtain ⟨d6, e160⟩ : ∃ d6 : M → M → M → M, ∀ (x0 x1 x2 : M), (d6 x0 x1 x2) = (d4 x0 (op (op x1 x2) x1)) := ⟨fun x0 x1 x2 => (d4 x0 (op (op x1 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e162 : ∀ (x0 x1 x2 : M), (d2 (d6 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e160 x0 x1 x2)) : (d2 (d6 x0 x1 x2) x1 x2) = (d2 (d4 x0 (op (op x1 x2) x1)) x1 x2)).trans ((e100 x0 x1 x2) : (d2 (d4 x0 (op (op x1 x2) x1)) x1 x2) = x0))
  have e163 : ∀ (x0 x1 x2 : M), (d6 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e160 (d2 x0 x1 x2) x1 x2) : (d6 (d2 x0 x1 x2) x1 x2) = (d4 (d2 x0 x1 x2) (op (op x1 x2) x1))).trans ((e159 x1 x2 x0) : (d4 (d2 x0 x1 x2) (op (op x1 x2) x1)) = x0))
  have e166 : ∀ (x0 x1 x2 : M), (d5 x0 (op (op x1 x2) x1)) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((e100 (d5 x0 (op (op x1 x2) x1)) x1 x2).symm : (d5 x0 (op (op x1 x2) x1)) = (d2 (d4 (d5 x0 (op (op x1 x2) x1)) (op (op x1 x2) x1)) x1 x2)).trans ((congrArg (fun (h : M) => (d2 h x1 x2)) (e139 x0 (op (op x1 x2) x1))) : (d2 (d4 (d5 x0 (op (op x1 x2) x1)) (op (op x1 x2) x1)) x1 x2) = (d2 x0 x1 x2)))
  have e168 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 (op (d5 x1 x2) x2)) x2 (d1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d4 x0 (op h x2)) x2 (d1 x1))) (e142 x2 x1).symm) : (d2 (d4 x0 (op (d5 x1 x2) x2)) x2 (d1 x1)) = (d2 (d4 x0 (op (op x2 (d1 x1)) x2)) x2 (d1 x1))).trans ((e100 x0 x2 (d1 x1)) : (d2 (d4 x0 (op (op x2 (d1 x1)) x2)) x2 (d1 x1)) = x0))
  have e170 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (d6 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 x2)) (e162 x0 x1 x2).symm) : (i2 x0 x1 x2) = (i2 (d2 (d6 x0 x1 x2) x1 x2) x1 x2)).trans ((e22 (d6 x0 x1 x2) x1 x2) : (i2 (d2 (d6 x0 x1 x2) x1 x2) x1 x2) = (d6 x0 x1 x2)))
  have e189 : ∀ (x0 x1 x2 : M), (d1 (d6 (op (op (op x0 x1) x0) x2) x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h)) (e170 (op (op (op x0 x1) x0) x2) x0 x1).symm) : (d1 (d6 (op (op (op x0 x1) x0) x2) x0 x1)) = (d1 (i2 (op (op (op x0 x1) x0) x2) x0 x1))).trans ((e26 x0 x1 x2) : (d1 (i2 (op (op (op x0 x1) x0) x2) x0 x1)) = x2))
  have e191 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (d1 (d6 x3 x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 (d6 h x0 x1))) (fun (h : M) => ⟨(op (op (op x0 x1) x0) h), (e189 x0 x1 h)⟩) (op (op (op x0 x1) x0) (d1 (d6 x3 x0 x1))) x3 (e189 x0 x1 (d1 (d6 x3 x0 x1)))
  obtain ⟨d7, e192⟩ : ∃ d7 : M → M → M → M, ∀ (x0 x1 x2 : M), (d7 x0 x1 x2) = (op (op (op x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e193 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d7 x2 x0 x1) := fun x0 x1 x2 => ((e192 x2 x0 x1).symm : (op (op (op x0 x1) x0) x2) = (d7 x2 x0 x1))
  have e195 : ∀ (x0 x1 x2 : M), (d7 (d1 (d6 x0 x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => (((e192 (d1 (d6 x0 x1 x2)) x1 x2) : (d7 (d1 (d6 x0 x1 x2)) x1 x2) = (op (op (op x1 x2) x1) (d1 (d6 x0 x1 x2)))).trans ((e191 x1 x2 x0) : (op (op (op x1 x2) x1) (d1 (d6 x0 x1 x2))) = x0))
  have e213 : ∀ (x0 x1 x2 : M), (d7 (d1 x0) x1 x2) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d7 (d1 h) x1 x2)) (e163 x0 x1 x2).symm) : (d7 (d1 x0) x1 x2) = (d7 (d1 (d6 (d2 x0 x1 x2) x1 x2)) x1 x2)).trans ((e195 (d2 x0 x1 x2) x1 x2) : (d7 (d1 (d6 (d2 x0 x1 x2) x1 x2)) x1 x2) = (d2 x0 x1 x2)))
  obtain ⟨d8, e263⟩ : ∃ d8 : M → M → M → M, ∀ (x0 x1 x2 : M), (d8 x0 x1 x2) = (d4 x0 (op (d5 x1 x2) x2)) := ⟨fun x0 x1 x2 => (d4 x0 (op (d5 x1 x2) x2)), fun x0 x1 x2 => rfl⟩
  have e264 : ∀ (x0 x1 x2 : M), (d4 x0 (op (d5 x1 x2) x2)) = (d8 x0 x1 x2) := fun x0 x1 x2 => ((e263 x0 x1 x2).symm : (d4 x0 (op (d5 x1 x2) x2)) = (d8 x0 x1 x2))
  have e265 : ∀ (x0 x1 x2 : M), (d2 (d8 x0 x1 x2) x2 (d1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2 (d1 x1))) (e263 x0 x1 x2)) : (d2 (d8 x0 x1 x2) x2 (d1 x1)) = (d2 (d4 x0 (op (d5 x1 x2) x2)) x2 (d1 x1))).trans ((e168 x0 x1 x2) : (d2 (d4 x0 (op (d5 x1 x2) x2)) x2 (d1 x1)) = x0))
  have e288 : ∀ (x0 x1 x2 : M), (d8 (d5 x0 (op (d5 x1 x2) x2)) x1 x2) = x0 := fun x0 x1 x2 => (((e264 (d5 x0 (op (d5 x1 x2) x2)) x1 x2).symm : (d8 (d5 x0 (op (d5 x1 x2) x2)) x1 x2) = (d4 (d5 x0 (op (d5 x1 x2) x2)) (op (d5 x1 x2) x2))).trans ((e139 x0 (op (d5 x1 x2) x2)) : (d4 (d5 x0 (op (d5 x1 x2) x2)) (op (d5 x1 x2) x2)) = x0))
  obtain ⟨d9, e321⟩ : ∃ d9 : M → M → M → M, ∀ (x0 x1 x2 : M), (d9 x0 x1 x2) = (d5 x0 (op (d5 x1 x2) x2)) := ⟨fun x0 x1 x2 => (d5 x0 (op (d5 x1 x2) x2)), fun x0 x1 x2 => rfl⟩
  have e322 : ∀ (x0 x1 x2 : M), (d5 x0 (op (d5 x1 x2) x2)) = (d9 x0 x1 x2) := fun x0 x1 x2 => ((e321 x0 x1 x2).symm : (d5 x0 (op (d5 x1 x2) x2)) = (d9 x0 x1 x2))
  have e323 : ∀ (x0 x1 x2 : M), (d8 (d9 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d8 h x1 x2)) (e321 x0 x1 x2)) : (d8 (d9 x0 x1 x2) x1 x2) = (d8 (d5 x0 (op (d5 x1 x2) x2)) x1 x2)).trans ((e288 x0 x1 x2) : (d8 (d5 x0 (op (d5 x1 x2) x2)) x1 x2) = x0))
  have e332 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (d1 x2)) = (d9 x0 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 (d1 x2))) (e323 x0 x2 x1).symm) : (d2 x0 x1 (d1 x2)) = (d2 (d8 (d9 x0 x2 x1) x2 x1) x1 (d1 x2))).trans ((e265 (d9 x0 x2 x1) x2 x1) : (d2 (d8 (d9 x0 x2 x1) x2 x1) x1 (d1 x2)) = (d9 x0 x2 x1)))
  have e340 : ∀ (x0 x1 x2 : M), (d9 x0 (d4 x1 x2) x2) = (d5 x0 (op x1 x2)) := fun x0 x1 x2 => (((e322 x0 (d4 x1 x2) x2).symm : (d9 x0 (d4 x1 x2) x2) = (d5 x0 (op (d5 (d4 x1 x2) x2) x2))).trans ((congrArg (fun (h : M) => (d5 x0 (op h x2))) (e140 x1 x2)) : (d5 x0 (op (d5 (d4 x1 x2) x2) x2)) = (d5 x0 (op x1 x2))))
  have e1296 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op h x1) x1)) (e213 x0 x1 x2).symm) : (op (op (d2 x0 x1 x2) x1) x1) = (op (op (d7 (d1 x0) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e193 x1 x2 (d1 x0)).symm) : (op (op (d7 (d1 x0) x1 x2) x1) x1) = (op (op (op (op (op x1 x2) x1) (d1 x0)) x1) x1))).trans ((congrArg (fun (h : M) => (op (op (op (op (op x1 x2) x1) h) x1) x1)) (e13 x0).symm) : (op (op (op (op (op x1 x2) x1) (d1 x0)) x1) x1) = (op (op (op (op (op x1 x2) x1) (op (op x0 x0) x0)) x1) x1))).trans ((e6 x1 x2 x0) : (op (op (op (op (op x1 x2) x1) (op (op x0 x0) x0)) x1) x1) = x0))
  have e1299 : ∀ (x1 x2 x3 : M), (d2 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d2 h x1 x2), (e1296 h x1 x2)⟩) (d2 (op (op x3 x1) x1) x1 x2) x3 (e1296 (op (op x3 x1) x1) x1 x2)
  have e1300 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e1299 x1 x2 x0) : (d2 (op (op x0 x1) x1) x1 x2) = x0)
  have e1341 : ∀ (x0 x1 : M), (d2 (d1 x0) x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0 x1)) (e13 x0).symm) : (d2 (d1 x0) x0 x1) = (d2 (op (op x0 x0) x0) x0 x1)).trans ((e1300 x0 x0 x1) : (d2 (op (op x0 x0) x0) x0 x1) = x0))
  have e1366 : ∀ (x0 x1 : M), (d9 (d1 x0) x1 x0) = x0 := fun x0 x1 => (((e332 (d1 x0) x0 x1).symm : (d9 (d1 x0) x1 x0) = (d2 (d1 x0) x0 (d1 x1))).trans ((e1341 x0 (d1 x1)) : (d2 (d1 x0) x0 (d1 x1)) = x0))
  have e1483 : ∀ (x0 x1 : M), (d5 (d1 x0) (op x1 x0)) = x0 := fun x0 x1 => (((e340 (d1 x0) x1 x0).symm : (d5 (d1 x0) (op x1 x0)) = (d9 (d1 x0) (d4 x1 x0) x0)).trans ((e1366 x0 (d4 x1 x0)) : (d9 (d1 x0) (d4 x1 x0) x0) = x0))
  have e1529 : ∀ (x0 x1 : M), (d5 (d1 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (d1 x0) h)) (e1296 x1 x0 x0).symm) : (d5 (d1 x0) x1) = (d5 (d1 x0) (op (op (d2 x1 x0 x0) x0) x0))).trans ((e1483 x0 (op (d2 x1 x0 x0) x0)) : (d5 (d1 x0) (op (op (d2 x1 x0 x0) x0) x0)) = x0))
  have e1533 : ∀ (x0 x1 : M), (d5 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e39 x0).symm) : (d5 x0 x1) = (d5 (d1 (d3 x0)) x1)).trans ((e1529 (d3 x0) x1) : (d5 (d1 (d3 x0)) x1) = (d3 x0)))
  have e1535 : ∀ (x0 : M), (d1 (d1 (d1 x0))) = x0 := fun x0 => (((e147 (d1 x0)).symm : (d1 (d1 (d1 x0))) = (d5 (d1 x0) (d5 (d1 x0) (d1 (d1 x0))))).trans ((e1529 x0 (d5 (d1 x0) (d1 (d1 x0)))) : (d5 (d1 x0) (d5 (d1 x0) (d1 (d1 x0)))) = x0))
  have e1538 : ∀ (x0 x1 x2 : M), (d2 (d1 x0) x1 x2) = x0 := fun x0 x1 x2 => (((e166 (d1 x0) x1 x2).symm : (d2 (d1 x0) x1 x2) = (d5 (d1 x0) (op (op x1 x2) x1))).trans ((e1529 x0 (op (op x1 x2) x1)) : (d5 (d1 x0) (op (op x1 x2) x1)) = x0))
  have e1621 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op x0 h)) (e1535 x1).symm) : (op x0 x1) = (op x0 (d1 (d1 (d1 x1))))).trans ((e142 x0 (d1 (d1 x1))) : (op x0 (d1 (d1 (d1 x1)))) = (d5 (d1 (d1 x1)) x0))).trans ((e1533 (d1 (d1 x1)) x0) : (d5 (d1 (d1 x1)) x0) = (d3 (d1 (d1 x1))))).trans ((e40 (d1 x1)) : (d3 (d1 (d1 x1))) = (d1 x1)))
  have e1665 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (d3 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e39 x0).symm) : (d2 x0 x1 x2) = (d2 (d1 (d3 x0)) x1 x2)).trans ((e1538 (d3 x0) x1 x2) : (d2 (d1 (d3 x0)) x1 x2) = (d3 x0)))
  have e1710 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((((e1621 (d1 x0) x0).symm : (d1 x0) = (op (d1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e1621 (d3 x1) x0).symm) : (op (d1 x0) x0) = (op (op (d3 x1) x0) x0))).trans ((congrArg (fun (h : M) => (op (op h x0) x0)) (e1665 x1 x0 x0).symm) : (op (op (d3 x1) x0) x0) = (op (op (d2 x1 x0 x0) x0) x0))).trans ((e1296 x1 x0 x0) : (op (op (d2 x1 x0 x0) x0) x0) = x1))
  intro ua ub
  exact (e1710 ua ua).symm.trans (e1710 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op (op x0 x0) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

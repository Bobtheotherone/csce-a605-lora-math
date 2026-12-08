import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) (op x1 x3))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) (op x1 x3)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op (op c910 c910) c910) (op c910 (op c900 c911))) c900) = (op (op (op (op c910 c910) c910) (op c910 (op c901 c911))) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) x0) (op x0 (op x1 x2))) x1) (op x0 x3)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x0) x0) (op x0 (op x1 x2))) x1) (op x0 x3)) = x1)
    have s2_4 : (op (op (op (op c910 c910) c910) (op c910 (op c900 c911))) c900) = (op (op (op (op c910 c910) c910) (op c910 (op c901 c911))) c901) := (hyp : (op (op (op (op c910 c910) c910) (op c910 (op c900 c911))) c900) = (op (op (op (op c910 c910) c910) (op c910 (op c901 c911))) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911 c900).symm : c900 = (op (op (op (op (op c910 c910) c910) (op c910 (op c900 c911))) c900) (op c910 c900))).trans ((congrArg (fun (h : M) => (op h (op c910 c900))) s2_4) : (op (op (op (op (op c910 c910) c910) (op c910 (op c900 c911))) c900) (op c910 c900)) = (op (op (op (op (op c910 c910) c910) (op c910 (op c901 c911))) c901) (op c910 c900)))).trans ((s2_3 c910 c901 c911 c900) : (op (op (op (op (op c910 c910) c910) (op c910 (op c901 c911))) c901) (op c910 c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (op x1 x1) x1) (op x1 (op (i1 x3 x1 x2) x2))) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) x1 x2) x0 (e2 x1 x2 (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) x0) (op x0 (op x1 x2))) x1) (op x0 x3)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x0) x0) (op x0 (op x1 x2))) x1) (op x0 x3)) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x0 x0) x0) (op x0 (op x1 x2))) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op (op (op x0 x0) x0) (op x0 (op x1 x2))) x1) x0 x2) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) x0) (op x0 (op (i1 x3 x0 x2) x2))) (i1 x3 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op (op (op x0 x0) x0) (op x0 (op h x2))) h), (e6 x0 h x2)⟩) (op (op (op (op x0 x0) x0) (op x0 (op (i1 x3 x0 x2) x2))) (i1 x3 x0 x2)) x3 (e6 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) := ⟨fun x0 x1 x2 => (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op x0 (op x1 x2))) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op x0 (op x1 x2))) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op (op x1 x1) x1) (op x1 (op (i1 x0 x1 x2) x2))) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op (op (op x1 x1) x1) (op x1 (op (i1 x0 x1 x2) x2))) (i1 x0 x1 x2)) = x0))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x3))) (e9 x1 x0 x2).symm) : (op (d1 x0 x1 x2) (op x1 x3)) = (op (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) (op x1 x3))).trans ((e4 x1 x0 x2 x3) : (op (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) (op x1 x3)) = x0))
  have e16 : ∀ (x1 x2 x3 x4 : M), (d1 (op x4 (op x1 x3)) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x3))) (fun (h : M) => ⟨(d1 h x1 x2), (e15 h x1 x2 x3)⟩) (d1 (op x4 (op x1 x3)) x1 x2) x4 (e15 (op x4 (op x1 x3)) x1 x2 x3)
  have e17 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 x2)) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e16 x1 x3 x2 x0) : (d1 (op x0 (op x1 x2)) x1 x3) = x0)
  have e18 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((e15 (i1 x0 x1 x2) x1 x2 x3).symm : (i1 x0 x1 x2) = (op (d1 (i1 x0 x1 x2) x1 x2) (op x1 x3))).trans ((congrArg (fun (h : M) => (op h (op x1 x3))) (e11 x0 x1 x2)) : (op (d1 (i1 x0 x1 x2) x1 x2) (op x1 x3)) = (op x0 (op x1 x3))))
  have e22 : ∀ (x0 x1 x2 x3 x4 : M), (op (d1 x0 (d1 x1 x2 x3) x4) x1) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op (d1 x0 (d1 x1 x2 x3) x4) h)) (e15 x1 x2 x3 x0).symm) : (op (d1 x0 (d1 x1 x2 x3) x4) x1) = (op (d1 x0 (d1 x1 x2 x3) x4) (op (d1 x1 x2 x3) (op x2 x0)))).trans ((e15 x0 (d1 x1 x2 x3) x4 (op x2 x0)) : (op (d1 x0 (d1 x1 x2 x3) x4) (op (d1 x1 x2 x3) (op x2 x0))) = x0))
  have e26 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e15 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (d1 x0 x1 x3) (op x1 x0)) x1 x2)).trans ((e17 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (d1 x0 x1 x3) (op x1 x0)) x1 x2) = (d1 x0 x1 x3)))
  have e29 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e26 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e36 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op (i1 (op (op x1 x1) x1) x1 x3) x0) := fun x0 x1 x2 x3 => (((e9 x1 x0 x2).symm : (d1 x0 x1 x2) = (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e18 (op (op x1 x1) x1) x1 x3 (op x0 x2)).symm) : (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) = (op (i1 (op (op x1 x1) x1) x1 x3) x0)))
  have e43 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op x0 (i1 x1 x2 x3)) x1 x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 (op x0 h) x1 x4)) (e18 x1 x2 x3 x0)) : (d1 (op x0 (i1 x1 x2 x3)) x1 x4) = (d1 (op x0 (op x1 (op x2 x0))) x1 x4)).trans ((e17 x0 x1 (op x2 x0) x4) : (d1 (op x0 (op x1 (op x2 x0))) x1 x4) = x0))
  obtain ⟨d2, e46⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0 (d1 x1 x0 x0) x0) := ⟨fun x0 x1 => (d1 x0 (d1 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e46 x0 x1)) : (op (d2 x0 x1) x1) = (op (d1 x0 (d1 x1 x0 x0) x0) x1)).trans ((e22 x0 x1 x0 x0 x0) : (op (d1 x0 (d1 x1 x0 x0) x0) x1) = x0))
  have e60 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d2 x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e48 x0 (op x1 x3)).symm) : (d1 x0 x1 x2) = (d1 (op (d2 x0 (op x1 x3)) (op x1 x3)) x1 x2)).trans ((e17 (d2 x0 (op x1 x3)) x1 x3 x2) : (d1 (op (d2 x0 (op x1 x3)) (op x1 x3)) x1 x2) = (d2 x0 (op x1 x3))))
  have e143 : ∀ (x1 x2 x3 x4 x5 : M), (op (d1 x5 x1 x4) (i1 x1 x2 x3)) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x1 x4)) (fun (h : M) => ⟨(op h (i1 x1 x2 x3)), (e43 h x1 x2 x3 x4)⟩) (op (d1 x5 x1 x4) (i1 x1 x2 x3)) x5 (e43 (d1 x5 x1 x4) x1 x2 x3 x4)
  obtain ⟨d3, e144⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (i1 x1 x0 x0)) := ⟨fun x0 x1 => (op x0 (i1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e146 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e144 x0 x1)) : (d1 (d3 x0 x1) x1 x2) = (d1 (op x0 (i1 x1 x0 x0)) x1 x2)).trans ((e43 x0 x1 x0 x0 x2) : (d1 (op x0 (i1 x1 x0 x0)) x1 x2) = x0))
  have e147 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => (((e144 (d1 x0 x1 x2) x1) : (d3 (d1 x0 x1 x2) x1) = (op (d1 x0 x1 x2) (i1 x1 (d1 x0 x1 x2) (d1 x0 x1 x2)))).trans ((e143 x1 (d1 x0 x1 x2) (d1 x0 x1 x2) x2 x0) : (op (d1 x0 x1 x2) (i1 x1 (d1 x0 x1 x2) (d1 x0 x1 x2))) = x0))
  have e155 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e146 x0 x1 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (d3 x0 x1) x1 x0) (op x1 x2))).trans ((e15 (d3 x0 x1) x1 x0 x2) : (op (d1 (d3 x0 x1) x1 x0) (op x1 x2)) = (d3 x0 x1)))
  have e156 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e146 x0 x1 x0).symm) : (i1 x0 x1 x2) = (i1 (d1 (d3 x0 x1) x1 x0) x1 x2)).trans ((e29 (d3 x0 x1) x1 x0 x2) : (i1 (d1 (d3 x0 x1) x1 x0) x1 x2) = (d3 x0 x1)))
  have e160 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((e60 (d3 x0 x1) x1 x0 x2).symm : (d2 (d3 x0 x1) (op x1 x2)) = (d1 (d3 x0 x1) x1 x0)).trans ((e146 x0 x1 x0) : (d1 (d3 x0 x1) x1 x0) = x0))
  have e167 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1)) (e60 x0 x1 x0 x2).symm) : (d3 (d2 x0 (op x1 x2)) x1) = (d3 (d1 x0 x1 x0) x1)).trans ((e147 x0 x1 x0) : (d3 (d1 x0 x1 x0) x1) = x0))
  have e186 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e155 x1 x2 x0).symm) : (op x0 (d3 x1 x2)) = (op x0 (op x1 (op x2 x0)))).trans ((e155 x0 x1 (op x2 x0)) : (op x0 (op x1 (op x2 x0))) = (d3 x0 x1)))
  have e189 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d3 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d3 x0 x1) h)) (e155 x1 x2 x0).symm) : (d2 (d3 x0 x1) (d3 x1 x2)) = (d2 (d3 x0 x1) (op x1 (op x2 x0)))).trans ((e160 x0 x1 (op x2 x0)) : (d2 (d3 x0 x1) (op x1 (op x2 x0))) = x0))
  have e197 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 (d3 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d2 x0 h) x1)) (e155 x1 x2 x0).symm) : (d3 (d2 x0 (d3 x1 x2)) x1) = (d3 (d2 x0 (op x1 (op x2 x0))) x1)).trans ((e167 x0 x1 (op x2 x0)) : (d3 (d2 x0 (op x1 (op x2 x0))) x1) = x0))
  have e211 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d3 x1 x2)) = (d2 x0 (d3 x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d3 x1 x2))) (e197 x0 x1 x3).symm) : (d2 x0 (d3 x1 x2)) = (d2 (d3 (d2 x0 (d3 x1 x3)) x1) (d3 x1 x2))).trans ((e189 (d2 x0 (d3 x1 x3)) x1 x2) : (d2 (d3 (d2 x0 (d3 x1 x3)) x1) (d3 x1 x2)) = (d2 x0 (d3 x1 x3))))
  have e378 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (d3 (op (op x1 x1) x1) x1) x0) := fun x0 x1 x2 => (((e36 x0 x1 x2 x0) : (d1 x0 x1 x2) = (op (i1 (op (op x1 x1) x1) x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e156 (op (op x1 x1) x1) x1 x0)) : (op (i1 (op (op x1 x1) x1) x1 x0) x0) = (op (d3 (op (op x1 x1) x1) x1) x0)))
  have e383 : ∀ (x0 x1 : M), (d3 (d3 (op (op x0 x0) x0) x0) x1) = x1 := fun x0 x1 => ((((e186 (d3 (op (op x0 x0) x0) x0) x1 x0).symm : (d3 (d3 (op (op x0 x0) x0) x0) x1) = (op (d3 (op (op x0 x0) x0) x0) (d3 x1 x0))).trans ((e378 (d3 x1 x0) x0 x0).symm : (op (d3 (op (op x0 x0) x0) x0) (d3 x1 x0)) = (d1 (d3 x1 x0) x0 x0))).trans ((e146 x1 x0 x0) : (d1 (d3 x1 x0) x0 x0) = x1))
  have e444 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 x0 h)) (e383 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (d3 (d3 (op (op x0 x0) x0) x0) x1))).trans ((e211 x0 (d3 (op (op x0 x0) x0) x0) x1 x2) : (d2 x0 (d3 (d3 (op (op x0 x0) x0) x0) x1)) = (d2 x0 (d3 (d3 (op (op x0 x0) x0) x0) x2)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e383 x0 x2)) : (d2 x0 (d3 (d3 (op (op x0 x0) x0) x0) x2)) = (d2 x0 x2)))
  have e451 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e444 x0 x2 x1).symm) : (op (d2 x0 x1) x2) = (op (d2 x0 x2) x2)).trans ((e48 x0 x2) : (op (d2 x0 x2) x2) = x0))
  have e466 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e160 x0 x2 x0).symm) : (op x0 x1) = (op (d2 (d3 x0 x2) (op x2 x0)) x1)).trans ((e451 (d3 x0 x2) (op x2 x0) x1) : (op (d2 (d3 x0 x2) (op x2 x0)) x1) = (d3 x0 x2)))
  have e499 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = x3 := fun x0 x1 x2 x3 => ((((e378 x0 x1 x2) : (d1 x0 x1 x2) = (op (d3 (op (op x1 x1) x1) x1) x0)).trans ((e466 (d3 (op (op x1 x1) x1) x1) x0 x3) : (op (d3 (op (op x1 x1) x1) x1) x0) = (d3 (d3 (op (op x1 x1) x1) x1) x3))).trans ((e383 x1 x3) : (d3 (d3 (op (op x1 x1) x1) x1) x3) = x3))
  intro ua ub
  exact (e499 ua ua ua ua).symm.trans (e499 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x1 (op x0 x2))) x0) (op x1 x3))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

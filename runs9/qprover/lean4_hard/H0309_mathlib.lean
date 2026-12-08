import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 x2))) (op (op x0 x0) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 x2))) (op (op x0 x0) x0))) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2))) x0) = x2)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 (op (op c900 (op c900 (op c900 c900))) (op (op c900 c900) c900))) c900)).trans ((congrArg (fun (h : M) => (op (op c900 (op (op c900 (op c900 (op c900 c900))) h)) c900)) s2_4) : (op (op c900 (op (op c900 (op c900 (op c900 c900))) (op (op c900 c900) c900))) c900) = (op (op c900 (op (op c900 (op c900 (op c900 c900))) (op (op c901 c901) c901))) c900))).trans ((s2_3 c900 c900 c901) : (op (op c900 (op (op c900 (op c900 (op c900 c900))) (op (op c901 c901) c901))) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => j2 (i1 (op (op x0 x0) x0)) x0 (e2 (op (op x0 x0) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 (op c910 c911))) (op (op c900 c900) c900)) = (op (op c910 (op c910 (op c910 c911))) (op (op c901 c901) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2))) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s4_7 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op (op x0 x0) x0)) = x0)
    have s4_8 : (op (op c910 (op c910 (op c910 c911))) (op (op c900 c900) c900)) = (op (op c910 (op c910 (op c910 c911))) (op (op c901 c901) c901)) := (hyp : (op (op c910 (op c910 (op c910 c911))) (op (op c900 c900) c900)) = (op (op c910 (op c910 (op c910 c911))) (op (op c901 c901) c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x0 x1))) x2)) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 (op x0 x1))) h)) x0)) (s4_6 x2).symm) : (op (op x0 (op (op x0 (op x0 (op x0 x1))) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op x0 x1))) (op (op (i1 x2) (i1 x2)) (i1 x2)))) x0)).trans ((s4_5 x0 x1 (i1 x2)) : (op (op x0 (op (op x0 (op x0 (op x0 x1))) (op (op (i1 x2) (i1 x2)) (i1 x2)))) x0) = (i1 x2)))
    have s4_12 : c900 = c901 := ((((((s4_7 c900).symm : c900 = (i1 (op (op c900 c900) c900))).trans ((s4_10 c910 c911 (op (op c900 c900) c900)).symm : (i1 (op (op c900 c900) c900)) = (op (op c910 (op (op c910 (op c910 (op c910 c911))) (op (op c900 c900) c900))) c910))).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s4_8) : (op (op c910 (op (op c910 (op c910 (op c910 c911))) (op (op c900 c900) c900))) c910) = (op (op c910 (op (op c910 (op c910 (op c910 c911))) (op (op c901 c901) c901))) c910))).trans ((s4_10 c910 c911 (op (op c901 c901) c901)) : (op (op c910 (op (op c910 (op c910 (op c910 c911))) (op (op c901 c901) c901))) c910) = (i1 (op (op c901 c901) c901)))).trans ((s4_7 c901) : (i1 (op (op c901 c901) c901)) = c901))
    exact (s4_12 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 (op x1 x2))) (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 (op x1 x2))) (op (op x0 x0) x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 (op x1 x2))) (op (op x0 x0) x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x1 (op x1 (op x1 x2))) (op (op x0 x0) x0)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x1 (op x1 (op x1 x2))) (op (op x0 x0) x0)) x1 x2) x0 (e4 x1 x2 (op (op x1 (op x1 (op x1 x2))) (op (op x0 x0) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2))) x0) = x2)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2)) x0 x1) = x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x0 (op x0 x1))) (d1 x2)) x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 (op x0 (op x0 x1))) h) x0 x1)) (e13 x2).symm) : (i2 (op (op x0 (op x0 (op x0 x1))) (d1 x2)) x0 x1) = (i2 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2)) x0 x1)).trans ((e10 x0 x1 x2) : (i2 (op (op x0 (op x0 (op x0 x1))) (op (op x2 x2) x2)) x0 x1) = x2))
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 (op x1 (op x1 x2))) (d1 x0)) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 (op x1 x2))) (d1 x0)), fun x0 x1 x2 => rfl⟩
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x0 x1))) (d1 x2)) = (d2 x2 x0 x1) := fun x0 x1 x2 => ((e20 x2 x0 x1).symm : (op (op x0 (op x0 (op x0 x1))) (d1 x2)) = (d2 x2 x0 x1))
  have e25 : ∀ (x0 x1 x3 : M), (d1 (i2 (op (op x0 (op x0 (op x0 x1))) x3) x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 (op (op x0 (op x0 (op x0 x1))) h) x0 x1)) (fun (h : M) => ⟨(d1 h), (e18 x0 x1 h)⟩) (d1 (i2 (op (op x0 (op x0 (op x0 x1))) x3) x0 x1)) x3 (e18 x0 x1 (i2 (op (op x0 (op x0 (op x0 x1))) x3) x0 x1))
  have e26 : ∀ (x0 x1 x2 : M), (d1 (i2 (op (op x0 (op x0 (op x0 x1))) x2) x0 x1)) = x2 := fun x0 x1 x2 => ((e25 x0 x1 x2) : (d1 (i2 (op (op x0 (op x0 (op x0 x1))) x2) x0 x1)) = x2)
  have e34 : ∀ (x0 x1 x3 : M), (i2 (op (op x0 (op x0 (op x0 x1))) (d1 x3)) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h)) (fun (h : M) => ⟨(i2 (op (op x0 (op x0 (op x0 x1))) h) x0 x1), (e26 x0 x1 h)⟩) (i2 (op (op x0 (op x0 (op x0 x1))) (d1 x3)) x0 x1) x3 (e26 x0 x1 (d1 x3))
  obtain ⟨d3, e35⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i2 (op (op x0 (op x0 (op x0 x0))) x0) x0 x0) := ⟨fun x0 => (i2 (op (op x0 (op x0 (op x0 x0))) x0) x0 x0), fun x0 => rfl⟩
  have e37 : ∀ (x0 : M), (d1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e35 x0)) : (d1 (d3 x0)) = (d1 (i2 (op (op x0 (op x0 (op x0 x0))) x0) x0 x0))).trans ((e26 x0 x0 x0) : (d1 (i2 (op (op x0 (op x0 (op x0 x0))) x0) x0 x0)) = x0))
  have e38 : ∀ (x0 : M), (d3 (d1 x0)) = x0 := fun x0 => (((e35 (d1 x0)) : (d3 (d1 x0)) = (i2 (op (op (d1 x0) (op (d1 x0) (op (d1 x0) (d1 x0)))) (d1 x0)) (d1 x0) (d1 x0))).trans ((e34 (d1 x0) (d1 x0) x0) : (i2 (op (op (d1 x0) (op (d1 x0) (op (d1 x0) (d1 x0)))) (d1 x0)) (d1 x0) (d1 x0)) = x0))
  have e44 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x0 x1))) x2) = (d2 (d3 x2) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 (op x0 x1))) h)) (e37 x2).symm) : (op (op x0 (op x0 (op x0 x1))) x2) = (op (op x0 (op x0 (op x0 x1))) (d1 (d3 x2)))).trans ((e21 x0 x1 (d3 x2)) : (op (op x0 (op x0 (op x0 x1))) (d1 (d3 x2))) = (d2 (d3 x2) x0 x1)))
  have e51 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op x0 (d2 h x0 x2)) x0)) (e38 x1).symm) : (op (op x0 (d2 x1 x0 x2)) x0) = (op (op x0 (d2 (d3 (d1 x1)) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e44 x0 x2 (d1 x1)).symm) : (op (op x0 (d2 (d3 (d1 x1)) x0 x2)) x0) = (op (op x0 (op (op x0 (op x0 (op x0 x2))) (d1 x1))) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 (op x0 x2))) h)) x0)) (e13 x1).symm) : (op (op x0 (op (op x0 (op x0 (op x0 x2))) (d1 x1))) x0) = (op (op x0 (op (op x0 (op x0 (op x0 x2))) (op (op x1 x1) x1))) x0))).trans ((e6 x0 x2 x1) : (op (op x0 (op (op x0 (op x0 (op x0 x2))) (op (op x1 x1) x1))) x0) = x1))
  have e52 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d2 h x0 x2)), (e51 x0 h x2)⟩) (op x0 (d2 (op x3 x0) x0 x2)) x3 (e51 x0 (op x3 x0) x2)
  obtain ⟨d4, e53⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (d2 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e55 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e53 x0 x1)) : (op (d4 x0 x1) x1) = (op (op x1 (d2 x0 x1 x0)) x1)).trans ((e51 x1 x0 x0) : (op (op x1 (d2 x0 x1 x0)) x1) = x0))
  have e56 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e53 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (op x1 (d2 (op x0 x1) x1 (op x0 x1)))).trans ((e52 x1 (op x0 x1) x0) : (op x1 (d2 (op x0 x1) x1 (op x0 x1))) = x0))
  have e57 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e52 x0 x2 x1) : (op x0 (d2 (op x1 x0) x0 x2)) = x1)
  have e58 : ∀ (x0 x2 x3 : M), (d2 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d2 h x0 x2), (e51 x0 h x2)⟩) (d2 (op (op x0 x3) x0) x0 x2) x3 (e51 x0 (op (op x0 x3) x0) x2)
  have e59 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e58 x0 x2 x1) : (d2 (op (op x0 x1) x0) x0 x2) = x1)
  have e78 : ∀ (x0 x1 x2 : M), (d4 x0 (d2 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (d2 (op x0 x1) x1 x2))) (e57 x1 x0 x2).symm) : (d4 x0 (d2 (op x0 x1) x1 x2)) = (d4 (op x1 (d2 (op x0 x1) x1 x2)) (d2 (op x0 x1) x1 x2))).trans ((e56 x1 (d2 (op x0 x1) x1 x2)) : (d4 (op x1 (d2 (op x0 x1) x1 x2)) (d2 (op x0 x1) x1 x2)) = x1))
  have e83 : ∀ (x0 x1 x2 : M), (d2 (d2 (d3 x0) x0 x1) x0 x2) = (op x0 (op x0 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0 x2)) (e44 x0 x1 x0).symm) : (d2 (d2 (d3 x0) x0 x1) x0 x2) = (d2 (op (op x0 (op x0 (op x0 x1))) x0) x0 x2)).trans ((e59 x0 (op x0 (op x0 x1)) x2) : (d2 (op (op x0 (op x0 (op x0 x1))) x0) x0 x2) = (op x0 (op x0 x1))))
  have e85 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = (d2 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e51 x1 x0 x3).symm) : (d2 x0 x1 x2) = (d2 (op (op x1 (d2 x0 x1 x3)) x1) x1 x2)).trans ((e59 x1 (d2 x0 x1 x3) x2) : (d2 (op (op x1 (d2 x0 x1 x3)) x1) x1 x2) = (d2 x0 x1 x3)))
  have e116 : ∀ (x0 x2 x3 : M), (d2 (op x0 (d4 x0 x3)) (d4 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d2 (op x0 h) h x2), (e78 x0 h x2)⟩) (d2 (op x0 (d4 x0 x3)) (d4 x0 x3) x2) x3 (e78 x0 (d4 x0 x3) x2)
  obtain ⟨d5, e117⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e119 : ∀ (x0 x1 : M), (d4 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e117 x1 x0)) : (d4 x0 (d5 x1 x0)) = (d4 x0 (d2 (op x0 x1) x1 x1))).trans ((e78 x0 x1 x1) : (d4 x0 (d2 (op x0 x1) x1 x1)) = x1))
  have e120 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e117 (d4 x0 x1) x0) : (d5 (d4 x0 x1) x0) = (d2 (op x0 (d4 x0 x1)) (d4 x0 x1) (d4 x0 x1))).trans ((e116 x0 (d4 x0 x1) x1) : (d2 (op x0 (d4 x0 x1)) (d4 x0 x1) (d4 x0 x1)) = x1))
  have e125 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e119 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d4 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e55 x1 (d5 x0 x1)) : (op (d4 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e128 : ∀ (x0 x1 : M), (d5 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x0 x1))) (e56 x0 x1).symm) : (d5 x0 (op x0 x1)) = (d5 (d4 (op x0 x1) x1) (op x0 x1))).trans ((e120 (op x0 x1) x1) : (d5 (d4 (op x0 x1) x1) (op x0 x1)) = x1))
  have e205 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e83 x0 x1 x0).symm : (op x0 (op x0 x1)) = (d2 (d2 (d3 x0) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d2 h x0 x0)) (e85 (d3 x0) x0 x2 x1).symm) : (d2 (d2 (d3 x0) x0 x1) x0 x0) = (d2 (d2 (d3 x0) x0 x2) x0 x0))).trans ((e83 x0 x2 x0) : (d2 (d2 (d3 x0) x0 x2) x0 x0) = (op x0 (op x0 x2))))
  have e221 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e128 x0 (op x0 x1)).symm : (op x0 x1) = (d5 x0 (op x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d5 x0 h)) (e205 x0 x2 x1).symm) : (d5 x0 (op x0 (op x0 x1))) = (d5 x0 (op x0 (op x0 x2))))).trans ((e128 x0 (op x0 x2)) : (d5 x0 (op x0 (op x0 x2))) = (op x0 x2)))
  have e237 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e221 x0 (d5 x0 x2) x1).symm : (op x0 x1) = (op x0 (d5 x0 x2))).trans ((e125 x0 x2) : (op x0 (d5 x0 x2)) = x2))
  intro ua ub
  exact (e237 ua ua ua).symm.trans (e237 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 x2))) (op (op x0 x0) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

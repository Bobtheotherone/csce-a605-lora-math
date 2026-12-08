import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 x2)) (op (op x0 x0) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 x2)) (op (op x0 x0) x0))) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op (op x2 x2) x2))) x0) = x2)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op c900 c900) (op (op c900 (op c900 c900)) (op (op c900 c900) c900))) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) (op (op c900 (op c900 c900)) h)) c900)) s2_4) : (op (op (op c900 c900) (op (op c900 (op c900 c900)) (op (op c900 c900) c900))) c900) = (op (op (op c900 c900) (op (op c900 (op c900 c900)) (op (op c901 c901) c901))) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op c900 c900) (op (op c900 (op c900 c900)) (op (op c901 c901) c901))) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => j2 (i1 (op (op x0 x0) x0)) x0 (e2 (op (op x0 x0) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 c911)) (op (op c900 c900) c900)) = (op (op c910 (op c910 c911)) (op (op c901 c901) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op (op x2 x2) x2))) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s4_7 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op (op x0 x0) x0)) = x0)
    have s4_8 : (op (op c910 (op c910 c911)) (op (op c900 c900) c900)) = (op (op c910 (op c910 c911)) (op (op c901 c901) c901)) := (hyp : (op (op c910 (op c910 c911)) (op (op c900 c900) c900)) = (op (op c910 (op c910 c911)) (op (op c901 c901) c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op (op x0 (op x0 x1)) h)) x0)) (s4_6 x2).symm) : (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0) = (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op (op (i1 x2) (i1 x2)) (i1 x2)))) x0)).trans ((s4_5 x0 x1 (i1 x2)) : (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op (op (i1 x2) (i1 x2)) (i1 x2)))) x0) = (i1 x2)))
    have s4_12 : c900 = c901 := ((((((s4_7 c900).symm : c900 = (i1 (op (op c900 c900) c900))).trans ((s4_10 c910 c911 (op (op c900 c900) c900)).symm : (i1 (op (op c900 c900) c900)) = (op (op (op c910 c910) (op (op c910 (op c910 c911)) (op (op c900 c900) c900))) c910))).trans ((congrArg (fun (h : M) => (op (op (op c910 c910) h) c910)) s4_8) : (op (op (op c910 c910) (op (op c910 (op c910 c911)) (op (op c900 c900) c900))) c910) = (op (op (op c910 c910) (op (op c910 (op c910 c911)) (op (op c901 c901) c901))) c910))).trans ((s4_10 c910 c911 (op (op c901 c901) c901)) : (op (op (op c910 c910) (op (op c910 (op c910 c911)) (op (op c901 c901) c901))) c910) = (i1 (op (op c901 c901) c901)))).trans ((s4_7 c901) : (i1 (op (op c901 c901) c901)) = c901))
    exact (s4_12 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 x2)) (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) (op (op x0 x0) x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) (op (op x0 x0) x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x1 (op x1 x2)) (op (op x0 x0) x0)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x1 (op x1 x2)) (op (op x0 x0) x0)) x1 x2) x0 (e4 x1 x2 (op (op x1 (op x1 x2)) (op (op x0 x0) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op (op x0 (op x0 x1)) (op (op x2 x2) x2))) x0) = x2)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x0 x1)) (op (op x2 x2) x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op x0 (op x0 x1)) (op (op x2 x2) x2)) x0 x1) = x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x0 x1)) (d1 x2)) x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 (op x0 x1)) h) x0 x1)) (e13 x2).symm) : (i2 (op (op x0 (op x0 x1)) (d1 x2)) x0 x1) = (i2 (op (op x0 (op x0 x1)) (op (op x2 x2) x2)) x0 x1)).trans ((e10 x0 x1 x2) : (i2 (op (op x0 (op x0 x1)) (op (op x2 x2) x2)) x0 x1) = x2))
  have e19 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (i2 x3 x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 h x0 x1)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h)), (e18 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (i2 x3 x0 x1))) x3 (e18 x0 x1 (i2 x3 x0 x1))
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 (op x1 x2)) (d1 x0)) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 x2)) (d1 x0)), fun x0 x1 x2 => rfl⟩
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d1 x2)) = (d2 x2 x0 x1) := fun x0 x1 x2 => ((e20 x2 x0 x1).symm : (op (op x0 (op x0 x1)) (d1 x2)) = (d2 x2 x0 x1))
  have e23 : ∀ (x0 x1 x2 : M), (d2 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e20 (i2 x0 x1 x2) x1 x2) : (d2 (i2 x0 x1 x2) x1 x2) = (op (op x1 (op x1 x2)) (d1 (i2 x0 x1 x2)))).trans ((e19 x1 x2 x0) : (op (op x1 (op x1 x2)) (d1 (i2 x0 x1 x2))) = x0))
  have e25 : ∀ (x0 x1 x3 : M), (d1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 (op (op x0 (op x0 x1)) h) x0 x1)) (fun (h : M) => ⟨(d1 h), (e18 x0 x1 h)⟩) (d1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1)) x3 (e18 x0 x1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1))
  have e26 : ∀ (x0 x1 x2 : M), (d1 (i2 (op (op x0 (op x0 x1)) x2) x0 x1)) = x2 := fun x0 x1 x2 => ((e25 x0 x1 x2) : (d1 (i2 (op (op x0 (op x0 x1)) x2) x0 x1)) = x2)
  have e28 : ∀ (x0 x1 : M), (i2 (op (op (op x0 x0) (d1 x0)) (d1 x1)) (op x0 x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op (op (op x0 x0) h) (d1 x1)) (op x0 x0) x0)) (e13 x0).symm) : (i2 (op (op (op x0 x0) (d1 x0)) (d1 x1)) (op x0 x0) x0) = (i2 (op (op (op x0 x0) (op (op x0 x0) x0)) (d1 x1)) (op x0 x0) x0)).trans ((e18 (op x0 x0) x0 x1) : (i2 (op (op (op x0 x0) (op (op x0 x0) x0)) (d1 x1)) (op x0 x0) x0) = x1))
  have e34 : ∀ (x0 x1 x3 : M), (i2 (op (op x0 (op x0 x1)) (d1 x3)) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h)) (fun (h : M) => ⟨(i2 (op (op x0 (op x0 x1)) h) x0 x1), (e26 x0 x1 h)⟩) (i2 (op (op x0 (op x0 x1)) (d1 x3)) x0 x1) x3 (e26 x0 x1 (d1 x3))
  obtain ⟨d3, e35⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i2 (op (op x0 (op x0 x0)) x0) x0 x0) := ⟨fun x0 => (i2 (op (op x0 (op x0 x0)) x0) x0 x0), fun x0 => rfl⟩
  have e37 : ∀ (x0 : M), (d1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e35 x0)) : (d1 (d3 x0)) = (d1 (i2 (op (op x0 (op x0 x0)) x0) x0 x0))).trans ((e26 x0 x0 x0) : (d1 (i2 (op (op x0 (op x0 x0)) x0) x0 x0)) = x0))
  have e38 : ∀ (x0 : M), (d3 (d1 x0)) = x0 := fun x0 => (((e35 (d1 x0)) : (d3 (d1 x0)) = (i2 (op (op (d1 x0) (op (d1 x0) (d1 x0))) (d1 x0)) (d1 x0) (d1 x0))).trans ((e34 (d1 x0) (d1 x0) x0) : (i2 (op (op (d1 x0) (op (d1 x0) (d1 x0))) (d1 x0)) (d1 x0) (d1 x0)) = x0))
  have e44 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d2 (d3 x2) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e37 x2).symm) : (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x1)) (d1 (d3 x2)))).trans ((e21 x0 x1 (d3 x2)) : (op (op x0 (op x0 x1)) (d1 (d3 x2))) = (d2 (d3 x2) x0 x1)))
  obtain ⟨d4, e52⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x1) (d1 x1)) (d1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x1) (d1 x1)) (d1 x0)), fun x0 x1 => rfl⟩
  have e53 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d1 x0)) (d1 x1)) = (d4 x1 x0) := fun x0 x1 => ((e52 x1 x0).symm : (op (op (op x0 x0) (d1 x0)) (d1 x1)) = (d4 x1 x0))
  have e54 : ∀ (x0 x1 : M), (i2 (d4 x0 x1) (op x1 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op x1 x1) x1)) (e52 x0 x1)) : (i2 (d4 x0 x1) (op x1 x1) x1) = (i2 (op (op (op x1 x1) (d1 x1)) (d1 x0)) (op x1 x1) x1)).trans ((e28 x1 x0) : (i2 (op (op (op x1 x1) (d1 x1)) (d1 x0)) (op x1 x1) x1) = x0))
  have e62 : ∀ (x0 x1 : M), (d2 x0 (op x1 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x1) x1)) (e54 x0 x1).symm) : (d2 x0 (op x1 x1) x1) = (d2 (i2 (d4 x0 x1) (op x1 x1) x1) (op x1 x1) x1)).trans ((e23 (d4 x0 x1) (op x1 x1) x1) : (d2 (i2 (d4 x0 x1) (op x1 x1) x1) (op x1 x1) x1) = (d4 x0 x1)))
  have e76 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d1 x0)) x1) = (d4 (d3 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (d1 x0)) h)) (e37 x1).symm) : (op (op (op x0 x0) (d1 x0)) x1) = (op (op (op x0 x0) (d1 x0)) (d1 (d3 x1)))).trans ((e53 x0 (d3 x1)) : (op (op (op x0 x0) (d1 x0)) (d1 (d3 x1))) = (d4 (d3 x1) x0)))
  have e93 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (d2 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op (op x0 x0) (d2 h x0 x2)) x0)) (e38 x1).symm) : (op (op (op x0 x0) (d2 x1 x0 x2)) x0) = (op (op (op x0 x0) (d2 (d3 (d1 x1)) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e44 x0 x2 (d1 x1)).symm) : (op (op (op x0 x0) (d2 (d3 (d1 x1)) x0 x2)) x0) = (op (op (op x0 x0) (op (op x0 (op x0 x2)) (d1 x1))) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 x0) (op (op x0 (op x0 x2)) h)) x0)) (e13 x1).symm) : (op (op (op x0 x0) (op (op x0 (op x0 x2)) (d1 x1))) x0) = (op (op (op x0 x0) (op (op x0 (op x0 x2)) (op (op x1 x1) x1))) x0))).trans ((e6 x0 x2 x1) : (op (op (op x0 x0) (op (op x0 (op x0 x2)) (op (op x1 x1) x1))) x0) = x1))
  have e94 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (d2 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d2 h x0 x2)), (e93 x0 h x2)⟩) (op (op x0 x0) (d2 (op x3 x0) x0 x2)) x3 (e93 x0 (op x3 x0) x2)
  obtain ⟨d6, e95⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op x1 x1) (d2 x0 x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (d2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e98 : ∀ (x0 x1 : M), (d6 (op x0 x1) x1) = x0 := fun x0 x1 => (((e95 (op x0 x1) x1) : (d6 (op x0 x1) x1) = (op (op x1 x1) (d2 (op x0 x1) x1 (op x0 x1)))).trans ((e94 x1 (op x0 x1) x0) : (op (op x1 x1) (d2 (op x0 x1) x1 (op x0 x1))) = x0))
  have e99 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d2 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e94 x0 x2 x1) : (op (op x0 x0) (d2 (op x1 x0) x0 x2)) = x1)
  have e100 : ∀ (x0 x2 x3 : M), (d2 (op (op (op x0 x0) x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(d2 h x0 x2), (e93 x0 h x2)⟩) (d2 (op (op (op x0 x0) x3) x0) x0 x2) x3 (e93 x0 (op (op (op x0 x0) x3) x0) x2)
  have e101 : ∀ (x0 x1 x2 : M), (d2 (op (op (op x0 x0) x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e100 x0 x2 x1) : (d2 (op (op (op x0 x0) x1) x0) x0 x2) = x1)
  have e102 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op (op (op x1 x1) x0) x1) := fun x0 x1 x2 => (((e93 x1 (i2 x0 x1 x2) x2).symm : (i2 x0 x1 x2) = (op (op (op x1 x1) (d2 (i2 x0 x1 x2) x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op (op (op x1 x1) h) x1)) (e23 x0 x1 x2)) : (op (op (op x1 x1) (d2 (i2 x0 x1 x2) x1 x2)) x1) = (op (op (op x1 x1) x0) x1)))
  have e133 : ∀ (x0 x1 x2 : M), (d6 x0 (d2 (op x0 x1) x1 x2)) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 h (d2 (op x0 x1) x1 x2))) (e99 x1 x0 x2).symm) : (d6 x0 (d2 (op x0 x1) x1 x2)) = (d6 (op (op x1 x1) (d2 (op x0 x1) x1 x2)) (d2 (op x0 x1) x1 x2))).trans ((e98 (op x1 x1) (d2 (op x0 x1) x1 x2)) : (d6 (op (op x1 x1) (d2 (op x0 x1) x1 x2)) (d2 (op x0 x1) x1 x2)) = (op x1 x1)))
  have e140 : ∀ (x0 x1 : M), (d2 (d4 (d3 x0) x0) x0 x1) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0 x1)) (e76 x0 x0).symm) : (d2 (d4 (d3 x0) x0) x0 x1) = (d2 (op (op (op x0 x0) (d1 x0)) x0) x0 x1)).trans ((e101 x0 (d1 x0) x1) : (d2 (op (op (op x0 x0) (d1 x0)) x0) x0 x1) = (d1 x0)))
  have e144 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = (d2 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e93 x1 x0 x3).symm) : (d2 x0 x1 x2) = (d2 (op (op (op x1 x1) (d2 x0 x1 x3)) x1) x1 x2)).trans ((e101 x1 (d2 x0 x1 x3) x2) : (d2 (op (op (op x1 x1) (d2 x0 x1 x3)) x1) x1 x2) = (d2 x0 x1 x3)))
  have e152 : ∀ (x0 x1 x2 x3 : M), (d2 (i2 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e144 (i2 x0 x1 x2) x1 x2 x3).symm : (d2 (i2 x0 x1 x2) x1 x3) = (d2 (i2 x0 x1 x2) x1 x2)).trans ((e23 x0 x1 x2) : (d2 (i2 x0 x1 x2) x1 x2) = x0))
  have e153 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x1) x2) = (d4 x0 x1) := fun x0 x1 x2 => (((e144 x0 (op x1 x1) x1 x2).symm : (d2 x0 (op x1 x1) x2) = (d2 x0 (op x1 x1) x1)).trans ((e62 x0 x1) : (d2 x0 (op x1 x1) x1) = (d4 x0 x1)))
  have e208 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x0) x1) x0 x2) = (d4 (d3 x0) x0) := fun x0 x1 x2 => ((((e102 (op (op x0 x0) x1) x0 x2) : (i2 (op (op x0 x0) x1) x0 x2) = (op (op (op x0 x0) (op (op x0 x0) x1)) x0)).trans ((e44 (op x0 x0) x1 x0) : (op (op (op x0 x0) (op (op x0 x0) x1)) x0) = (d2 (d3 x0) (op x0 x0) x1))).trans ((e153 (d3 x0) x0 x1) : (d2 (d3 x0) (op x0 x0) x1) = (d4 (d3 x0) x0)))
  have e337 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0) := fun x0 x1 => ((((e152 (op (op x0 x0) x1) x0 x0 x0).symm : (op (op x0 x0) x1) = (d2 (i2 (op (op x0 x0) x1) x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (d2 h x0 x0)) (e208 x0 x1 x0)) : (d2 (i2 (op (op x0 x0) x1) x0 x0) x0 x0) = (d2 (d4 (d3 x0) x0) x0 x0))).trans ((e140 x0 x0) : (d2 (d4 (d3 x0) x0) x0 x0) = (d1 x0)))
  have e349 : ∀ (x0 x1 : M), (op x0 x0) = (d6 (d1 x0) x1) := fun x0 x1 => (((e98 (op x0 x0) x1).symm : (op x0 x0) = (d6 (op (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e337 x0 x1)) : (d6 (op (op x0 x0) x1) x1) = (d6 (d1 x0) x1)))
  have e365 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => (((e133 (d1 x1) x0 x0).symm : (op x0 x0) = (d6 (d1 x1) (d2 (op (d1 x1) x0) x0 x0))).trans ((e349 x1 (d2 (op (d1 x1) x0) x0 x0)).symm : (d6 (d1 x1) (d2 (op (d1 x1) x0) x0 x0)) = (op x1 x1)))
  have e383 : ∀ (x0 x1 : M), (d1 x0) = (d1 x1) := fun x0 x1 => ((((e337 x0 x0).symm : (d1 x0) = (op (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e365 x1 x0).symm) : (op (op x0 x0) x0) = (op (op x1 x1) x0))).trans ((e337 x1 x0) : (op (op x1 x1) x0) = (d1 x1)))
  have e385 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((e383 (d3 x1) x0).symm : (d1 x0) = (d1 (d3 x1))).trans ((e37 x1) : (d1 (d3 x1)) = x1))
  intro ua ub
  exact (e385 ua ua).symm.trans (e385 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 x2)) (op (op x0 x0) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

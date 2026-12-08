import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 (op x0 x1)) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 (op x0 x1)) x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2))) x0) = x2)
    have s2_4 : (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901) := (hyp : (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c910 (op c910 c900)) (op (op c900 (op c900 c910)) c900))) c910)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 (op c910 c900)) h)) c910)) s2_4) : (op (op c910 (op (op c910 (op c910 c900)) (op (op c900 (op c900 c910)) c900))) c910) = (op (op c910 (op (op c910 (op c910 c900)) (op (op c901 (op c901 c910)) c901))) c910))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op (op c910 (op c910 c900)) (op (op c901 (op c901 c910)) c901))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (i1 x2 x1) x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 x1)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x0 x1)) x0) x1) x0 (e2 x1 (op (op x0 (op x0 x1)) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 c911)) (op (op c900 (op c900 c910)) c900)) = (op (op c910 (op c910 c911)) (op (op c901 (op c901 c910)) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2))) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1)) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 x1)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x0 x1)) x0) x1) = x0)
    have s4_8 : (op (op c910 (op c910 c911)) (op (op c900 (op c900 c910)) c900)) = (op (op c910 (op c910 c911)) (op (op c901 (op c901 c910)) c901)) := (hyp : (op (op c910 (op c910 c911)) (op (op c900 (op c900 c910)) c900)) = (op (op c910 (op c910 c911)) (op (op c901 (op c901 c910)) c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 x1)) h)) x0)) (s4_6 x2 x0).symm) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) = (op (op x0 (op (op x0 (op x0 x1)) (op (op (i1 x2 x0) (op (i1 x2 x0) x0)) (i1 x2 x0)))) x0)).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op x0 (op (op x0 (op x0 x1)) (op (op (i1 x2 x0) (op (i1 x2 x0) x0)) (i1 x2 x0)))) x0) = (i1 x2 x0)))
    have s4_16 : c900 = c901 := ((((((s4_7 c900 c910).symm : c900 = (i1 (op (op c900 (op c900 c910)) c900) c910)).trans ((s4_10 c910 c911 (op (op c900 (op c900 c910)) c900)).symm : (i1 (op (op c900 (op c900 c910)) c900) c910) = (op (op c910 (op (op c910 (op c910 c911)) (op (op c900 (op c900 c910)) c900))) c910))).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s4_8) : (op (op c910 (op (op c910 (op c910 c911)) (op (op c900 (op c900 c910)) c900))) c910) = (op (op c910 (op (op c910 (op c910 c911)) (op (op c901 (op c901 c910)) c901))) c910))).trans ((s4_10 c910 c911 (op (op c901 (op c901 c910)) c901)) : (op (op c910 (op (op c910 (op c910 c911)) (op (op c901 (op c901 c910)) c901))) c910) = (i1 (op (op c901 (op c901 c910)) c901) c910))).trans ((s4_7 c901 c910) : (i1 (op (op c901 (op c901 c910)) c901) c910) = c901))
    exact (s4_16 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 x2)) (op (op (i2 x3 x1 x2) (op (i2 x3 x1 x2) x1)) (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) (op (op x0 (op x0 x1)) x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) (op (op x0 (op x0 x1)) x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x1 (op x1 x2)) (op (op x0 (op x0 x1)) x0)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x1 (op x1 x2)) (op (op x0 (op x0 x1)) x0)) x1 x2) x0 (e4 x1 x2 (op (op x1 (op x1 x2)) (op (op x0 (op x0 x1)) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2))) x0) = x2)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2)) x0 x1) = x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op x0 (op x0 x1)) x0) = (d1 x0 x1))
  have e19 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x0 x1)) (d1 x2 x0)) x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 (op x0 x1)) h) x0 x1)) (e13 x2 x0).symm) : (i2 (op (op x0 (op x0 x1)) (d1 x2 x0)) x0 x1) = (i2 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2)) x0 x1)).trans ((e10 x0 x1 x2) : (i2 (op (op x0 (op x0 x1)) (op (op x2 (op x2 x0)) x2)) x0 x1) = x2))
  have e20 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (i2 x3 x0 x1) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 h x0 x1)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x0)), (e19 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (i2 x3 x0 x1) x0)) x3 (e19 x0 x1 (i2 x3 x0 x1))
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 (op x1 x2)) (d1 x0 x1)) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 x2)) (d1 x0 x1)), fun x0 x1 x2 => rfl⟩
  have e22 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d1 x2 x0)) = (d2 x2 x0 x1) := fun x0 x1 x2 => ((e21 x2 x0 x1).symm : (op (op x0 (op x0 x1)) (d1 x2 x0)) = (d2 x2 x0 x1))
  have e24 : ∀ (x0 x1 x2 : M), (d2 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e21 (i2 x0 x1 x2) x1 x2) : (d2 (i2 x0 x1 x2) x1 x2) = (op (op x1 (op x1 x2)) (d1 (i2 x0 x1 x2) x1))).trans ((e20 x1 x2 x0) : (op (op x1 (op x1 x2)) (d1 (i2 x0 x1 x2) x1)) = x0))
  have e26 : ∀ (x0 x1 x3 : M), (d1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 (op (op x0 (op x0 x1)) h) x0 x1)) (fun (h : M) => ⟨(d1 h x0), (e19 x0 x1 h)⟩) (d1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1) x0) x3 (e19 x0 x1 (i2 (op (op x0 (op x0 x1)) x3) x0 x1))
  have e27 : ∀ (x0 x1 x2 : M), (d1 (i2 (op (op x0 (op x0 x1)) x2) x0 x1) x0) = x2 := fun x0 x1 x2 => ((e26 x0 x1 x2) : (d1 (i2 (op (op x0 (op x0 x1)) x2) x0 x1) x0) = x2)
  have e36 : ∀ (x0 x1 x3 : M), (i2 (op (op x0 (op x0 x1)) (d1 x3 x0)) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(i2 (op (op x0 (op x0 x1)) h) x0 x1), (e27 x0 x1 h)⟩) (i2 (op (op x0 (op x0 x1)) (d1 x3 x0)) x0 x1) x3 (e27 x0 x1 (d1 x3 x0))
  obtain ⟨d3, e37⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i2 (op (op x1 (op x1 x0)) x0) x1 x0) := ⟨fun x0 x1 => (i2 (op (op x1 (op x1 x0)) x0) x1 x0), fun x0 x1 => rfl⟩
  have e39 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e37 x0 x1)) : (d1 (d3 x0 x1) x1) = (d1 (i2 (op (op x1 (op x1 x0)) x0) x1 x0) x1)).trans ((e27 x1 x0 x0) : (d1 (i2 (op (op x1 (op x1 x0)) x0) x1 x0) x1) = x0))
  have e40 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e37 (d1 x0 x1) x1) : (d3 (d1 x0 x1) x1) = (i2 (op (op x1 (op x1 (d1 x0 x1))) (d1 x0 x1)) x1 (d1 x0 x1))).trans ((e36 x1 (d1 x0 x1) x0) : (i2 (op (op x1 (op x1 (d1 x0 x1))) (d1 x0 x1)) x1 (d1 x0 x1)) = x0))
  have e41 : ∀ (x0 x1 : M), (d1 (i2 (d1 x0 x1) x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (i2 h x0 x1) x0)) (e13 x0 x1).symm) : (d1 (i2 (d1 x0 x1) x0 x1) x0) = (d1 (i2 (op (op x0 (op x0 x1)) x0) x0 x1) x0)).trans ((e27 x0 x1 x0) : (d1 (i2 (op (op x0 (op x0 x1)) x0) x0 x1) x0) = x0))
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d2 (d3 x2 x0) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e39 x2 x0).symm) : (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x1)) (d1 (d3 x2 x0) x0))).trans ((e22 x0 x1 (d3 x2 x0)) : (op (op x0 (op x0 x1)) (d1 (d3 x2 x0) x0)) = (d2 (d3 x2 x0) x0 x1)))
  have e57 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) x0 x1) = (d3 x0 x0) := fun x0 x1 => (((e40 (i2 (d1 x0 x1) x0 x1) x0).symm : (i2 (d1 x0 x1) x0 x1) = (d3 (d1 (i2 (d1 x0 x1) x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e41 x0 x1)) : (d3 (d1 (i2 (d1 x0 x1) x0 x1) x0) x0) = (d3 x0 x0)))
  have e60 : ∀ (x0 x1 : M), (d2 (d3 x0 x0) x0 x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0 x1)) (e57 x0 x1).symm) : (d2 (d3 x0 x0) x0 x1) = (d2 (i2 (d1 x0 x1) x0 x1) x0 x1)).trans ((e24 (d1 x0 x1) x0 x1) : (d2 (i2 (d1 x0 x1) x0 x1) x0 x1) = (d1 x0 x1)))
  have e68 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op (op x0 (d2 h x0 x2)) x0)) (e40 x1 x0).symm) : (op (op x0 (d2 x1 x0 x2)) x0) = (op (op x0 (d2 (d3 (d1 x1 x0) x0) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e47 x0 x2 (d1 x1 x0)).symm) : (op (op x0 (d2 (d3 (d1 x1 x0) x0) x0 x2)) x0) = (op (op x0 (op (op x0 (op x0 x2)) (d1 x1 x0))) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 x2)) h)) x0)) (e60 x1 x0).symm) : (op (op x0 (op (op x0 (op x0 x2)) (d1 x1 x0))) x0) = (op (op x0 (op (op x0 (op x0 x2)) (d2 (d3 x1 x1) x1 x0))) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 x2)) h)) x0)) (e47 x1 x0 x1).symm) : (op (op x0 (op (op x0 (op x0 x2)) (d2 (d3 x1 x1) x1 x0))) x0) = (op (op x0 (op (op x0 (op x0 x2)) (op (op x1 (op x1 x0)) x1))) x0))).trans ((e6 x0 x2 x1) : (op (op x0 (op (op x0 (op x0 x2)) (op (op x1 (op x1 x0)) x1))) x0) = x1))
  have e75 : ∀ (x0 x2 x3 : M), (d2 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d2 h x0 x2), (e68 x0 h x2)⟩) (d2 (op (op x0 x3) x0) x0 x2) x3 (e68 x0 (op (op x0 x3) x0) x2)
  have e76 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e75 x0 x2 x1) : (d2 (op (op x0 x1) x0) x0 x2) = x1)
  have e100 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 h x0 x2)) (e60 x0 x1).symm) : (d2 (d1 x0 x1) x0 x2) = (d2 (d2 (d3 x0 x0) x0 x1) x0 x2)).trans ((congrArg (fun (h : M) => (d2 h x0 x2)) (e47 x0 x1 x0).symm) : (d2 (d2 (d3 x0 x0) x0 x1) x0 x2) = (d2 (op (op x0 (op x0 x1)) x0) x0 x2))).trans ((e76 x0 (op x0 x1) x2) : (d2 (op (op x0 (op x0 x1)) x0) x0 x2) = (op x0 x1)))
  have e102 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = (d2 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e68 x1 x0 x3).symm) : (d2 x0 x1 x2) = (d2 (op (op x1 (d2 x0 x1 x3)) x1) x1 x2)).trans ((e76 x1 (d2 x0 x1 x3) x2) : (d2 (op (op x1 (d2 x0 x1 x3)) x1) x1 x2) = (d2 x0 x1 x3)))
  have e109 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => ((((e60 x0 x1).symm : (d1 x0 x1) = (d2 (d3 x0 x0) x0 x1)).trans ((e102 (d3 x0 x0) x0 x1 x2) : (d2 (d3 x0 x0) x0 x1) = (d2 (d3 x0 x0) x0 x2))).trans ((e60 x0 x2) : (d2 (d3 x0 x0) x0 x2) = (d1 x0 x2)))
  have e189 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e100 x0 x1 x0).symm : (op x0 x1) = (d2 (d1 x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d2 h x0 x0)) (e109 x0 x2 x1).symm) : (d2 (d1 x0 x1) x0 x0) = (d2 (d1 x0 x2) x0 x0))).trans ((e100 x0 x2 x0) : (d2 (d1 x0 x2) x0 x0) = (op x0 x2)))
  have e201 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e76 x0 x0 x0).symm : x0 = (d2 (op (op x0 x0) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d2 (op h x0) x0 x0)) (e189 x0 x1 x0).symm) : (d2 (op (op x0 x0) x0) x0 x0) = (d2 (op (op x0 x1) x0) x0 x0))).trans ((e76 x0 x1 x0) : (d2 (op (op x0 x1) x0) x0 x0) = x1))
  intro ua ub
  exact (e201 ua ua).symm.trans (e201 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op (op x0 (op x0 x1)) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

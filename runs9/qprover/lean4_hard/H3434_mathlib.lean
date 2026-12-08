import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 (op x1 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 (op x1 x0))) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 (op x0 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 (op x0 x1))) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op (op c910 c900) c900) c910) (op c910 (op c910 c900))) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op h c900) c910) (op c910 (op c910 c900))) c910) c910)) s2_4) : (op (op (op (op (op (op c910 c900) c900) c910) (op c910 (op c910 c900))) c910) c910) = (op (op (op (op (op (op c910 c901) c900) c910) (op c910 (op c910 c900))) c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c910 c901) c900) c910) (op c910 h)) c910) c910)) s2_4) : (op (op (op (op (op (op c910 c901) c900) c910) (op c910 (op c910 c900))) c910) c910) = (op (op (op (op (op (op c910 c901) c900) c910) (op c910 (op c910 c901))) c910) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op (op (op c910 c901) c900) c910) (op c910 (op c910 c901))) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) c911) = (op (op c901 c910) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 (op x0 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 (op x0 x1))) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 (op x1 x2))) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 (op x1 x2))) x1) x1)) (s4_6 (op x1 x2) x0).symm) : (op (op (op (op x0 x1) (op x1 (op x1 x2))) x1) x1) = (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 (op x1 x2))) x1) x1)).trans ((s4_5 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 (op x1 x2))) x1) x1) = x2))
    have s4_19 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x1 x2))) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 (op x1 x2))) x1) x1)) (s4_10 x0 x1 x0).symm) : (op (op (op x0 (op x1 (op x1 x2))) x1) x1) = (op (op (op (op (op (op (op x0 x1) (op x1 (op x1 x0))) x1) x1) (op x1 (op x1 x2))) x1) x1)).trans ((s4_10 (op (op (op x0 x1) (op x1 (op x1 x0))) x1) x1 x2) : (op (op (op (op (op (op (op x0 x1) (op x1 (op x1 x0))) x1) x1) (op x1 (op x1 x2))) x1) x1) = x2))
    have s4_23 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_19 x0 (op x1 (op x1 x2)) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op x0 (op (op x1 (op x1 x2)) (op (op x1 (op x1 x2)) x0))) (op x1 (op x1 x2))) (op x1 (op x1 x2))) x1) x1)).trans ((s4_19 (op (op x0 (op (op x1 (op x1 x2)) (op (op x1 (op x1 x2)) x0))) (op x1 (op x1 x2))) x1 x2) : (op (op (op (op (op x0 (op (op x1 (op x1 x2)) (op (op x1 (op x1 x2)) x0))) (op x1 (op x1 x2))) (op x1 (op x1 x2))) x1) x1) = x2))
    exact (((s4_23 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s4_23 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x1) x2) x1 x2) x0 (e4 x1 x2 (op (op x0 x1) x2))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 (op x0 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 (op x0 x1))) x0) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (op (i2 x0 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) x2) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 x1) x2) x1 x2) = x0)
  have e13 : ∀ (x1 x2 x3 : M), (op (i2 (op x3 x2) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (i2 h x1 x2) x1), (e9 h x1 x2)⟩) (op (i2 (op x3 x2) x1 x2) x1) x3 (e9 (op x3 x2) x1 x2)
  have e18 : ∀ (x0 x1 x2 : M), (op (i2 (op x0 x1) x2 x1) x2) = x0 := fun x0 x1 x2 => ((e13 x2 x1 x0) : (op (i2 (op x0 x1) x2 x1) x2) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i1 x0 (op (i2 x0 x1 x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (i2 x0 x1 x2) x1))) (e9 x0 x1 x2).symm) : (i1 x0 (op (i2 x0 x1 x2) x1)) = (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1))).trans ((e8 (op (i2 x0 x1 x2) x1) x2) : (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1)) = x2))
  have e29 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 (i1 x0 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 h x1 (i1 x0 x2)) x1)) (e7 x2 x0).symm) : (op (i2 x0 x1 (i1 x0 x2)) x1) = (op (i2 (op x2 (i1 x0 x2)) x1 (i1 x0 x2)) x1)).trans ((e18 x2 (i1 x0 x2) x1) : (op (i2 (op x2 (i1 x0 x2)) x1 (i1 x0 x2)) x1) = x2))
  have e30 : ∀ (x0 x1 x2 : M), (i1 x0 (i2 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (i2 (op x0 x1) x2 x1))) (e18 x0 x1 x2).symm) : (i1 x0 (i2 (op x0 x1) x2 x1)) = (i1 (op (i2 (op x0 x1) x2 x1) x2) (i2 (op x0 x1) x2 x1))).trans ((e8 (i2 (op x0 x1) x2 x1) x2) : (i1 (op (i2 (op x0 x1) x2 x1) x2) (i2 (op x0 x1) x2 x1)) = x2))
  have e38 : ∀ (x0 x1 x2 : M), (i2 (op x0 x1) (i1 x0 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op h x1) (i1 x0 x2) x1)) (e7 x2 x0).symm) : (i2 (op x0 x1) (i1 x0 x2) x1) = (i2 (op (op x2 (i1 x0 x2)) x1) (i1 x0 x2) x1)).trans ((e10 x2 (i1 x0 x2) x1) : (i2 (op (op x2 (i1 x0 x2)) x1) (i1 x0 x2) x1) = x2))
  have e41 : ∀ (x0 x1 x3 : M), (op (i2 x0 x1 (i1 x0 x3)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (i2 x0 x1 h) x1), (e20 x0 x1 h)⟩) (op (i2 x0 x1 (i1 x0 x3)) x1) x3 (e20 x0 x1 (i1 x0 x3))
  obtain ⟨d2, e42⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e42 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (i2 x0 x1 x1) x1))).trans ((e20 x0 x1 x1) : (i1 x0 (op (i2 x0 x1 x1) x1)) = x1))
  have e45 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e42 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e41 x0 (i1 x0 x1) x1) : (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e44 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i1 x1 (d2 x0 x1)))).trans ((e7 (d2 x0 x1) x1) : (op (d2 x0 x1) (i1 x1 (d2 x0 x1))) = x1))
  have e51 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e8 x1 x0).symm) : (d2 x0 (op x1 x0)) = (d2 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e45 (op x1 x0) x1) : (d2 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e52 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) x1) = (d2 x2 x0) := fun x0 x1 x2 => (((e45 x0 (op (i2 x0 x1 x2) x1)).symm : (op (i2 x0 x1 x2) x1) = (d2 (i1 x0 (op (i2 x0 x1 x2) x1)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e20 x0 x1 x2)) : (d2 (i1 x0 (op (i2 x0 x1 x2) x1)) x0) = (d2 x2 x0)))
  have e71 : ∀ (x0 x1 x2 : M), (i2 x0 x1 (i1 x0 x2)) = (d2 x1 x2) := fun x0 x1 x2 => (((e51 x1 (i2 x0 x1 (i1 x0 x2))).symm : (i2 x0 x1 (i1 x0 x2)) = (d2 x1 (op (i2 x0 x1 (i1 x0 x2)) x1))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e29 x0 x1 x2)) : (d2 x1 (op (i2 x0 x1 (i1 x0 x2)) x1)) = (d2 x1 x2)))
  have e78 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) (i2 x1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (d2 x0 x1) (i2 h x2 x0))) (e48 x0 x1).symm) : (i1 (d2 x0 x1) (i2 x1 x2 x0)) = (i1 (d2 x0 x1) (i2 (op (d2 x0 x1) x0) x2 x0))).trans ((e30 (d2 x0 x1) x0 x2) : (i1 (d2 x0 x1) (i2 (op (d2 x0 x1) x0) x2 x0)) = x2))
  have e89 : ∀ (x0 x1 x2 : M), (i2 x0 (i1 (d2 x1 x0) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (i1 (d2 x1 x0) x2) x1)) (e48 x1 x0).symm) : (i2 x0 (i1 (d2 x1 x0) x2) x1) = (i2 (op (d2 x1 x0) x1) (i1 (d2 x1 x0) x2) x1)).trans ((e38 (d2 x1 x0) x1 x2) : (i2 (op (d2 x1 x0) x1) (i1 (d2 x1 x0) x2) x1) = x2))
  have e93 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 x2)) = (i2 x2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e52 x2 x0 x1).symm) : (d2 x0 (d2 x1 x2)) = (d2 x0 (op (i2 x2 x0 x1) x0))).trans ((e51 x0 (i2 x2 x0 x1)) : (d2 x0 (op (i2 x2 x0 x1) x0)) = (i2 x2 x0 x1)))
  have e134 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op (op x3 x0) x0)) x2) x0) (op x0 (op x0 (op (op x3 x0) x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) x2) x0) (op x0 (op x0 h))), (e6 x0 h x2)⟩) (op (op (op (op x0 (op (op x3 x0) x0)) x2) x0) (op x0 (op x0 (op (op x3 x0) x0)))) x3 (e6 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e135⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op (op x1 x0) x0) x1) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) x1) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e137 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e135 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op (op (op (op x1 x0) x0) x1) (op x1 (op x1 x0))) x1) x1)).trans ((e6 x1 x0 x0) : (op (op (op (op (op (op x1 x0) x0) x1) (op x1 (op x1 x0))) x1) x1) = x0))
  have e138 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e135 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) x1) (op x1 (op x1 (op (op x0 x1) x1))))).trans ((e134 x1 (op (op x0 x1) x1) x0) : (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) x1) (op x1 (op x1 (op (op x0 x1) x1)))) = x0))
  have e140 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 (op x1 x2))) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 (op x1 x2))) x1) x1)) (e7 (op x1 x2) x0).symm) : (op (op (op (op x0 x1) (op x1 (op x1 x2))) x1) x1) = (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 (op x1 x2))) x1) x1)).trans ((e6 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 (op x1 x2))) x1) x1) = x2))
  have e151 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x1 x0) := fun x0 x1 => (((e51 x1 (op (d3 x0 x1) x1)).symm : (op (d3 x0 x1) x1) = (d2 x1 (op (op (d3 x0 x1) x1) x1))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e137 x0 x1)) : (d2 x1 (op (op (d3 x0 x1) x1) x1)) = (d2 x1 x0)))
  have e157 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e48 x1 x0).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x1 x0) x1) x1) x1)).trans ((e138 (d2 x1 x0) x1) : (d3 (op (op (d2 x1 x0) x1) x1) x1) = (d2 x1 x0)))
  have e170 : ∀ (x0 x1 : M), (i2 x0 x1 x1) = (d3 x0 x1) := fun x0 x1 => ((((e93 x1 x1 x0).symm : (i2 x0 x1 x1) = (d2 x1 (d2 x1 x0))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e151 x0 x1).symm) : (d2 x1 (d2 x1 x0)) = (d2 x1 (op (d3 x0 x1) x1)))).trans ((e51 x1 (d3 x0 x1)) : (d2 x1 (op (d3 x0 x1) x1)) = (d3 x0 x1)))
  have e173 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = (d3 x0 (i1 x0 x1)) := fun x0 x1 => (((e71 x0 (i1 x0 x1) x1).symm : (d2 (i1 x0 x1) x1) = (i2 x0 (i1 x0 x1) (i1 x0 x1))).trans ((e170 x0 (i1 x0 x1)) : (i2 x0 (i1 x0 x1) (i1 x0 x1)) = (d3 x0 (i1 x0 x1))))
  have e175 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = (d3 (d2 x0 x1) x0) := fun x0 x1 => (((e157 (d3 x1 x0) x0).symm : (d2 x0 (d3 x1 x0)) = (d3 (op (d3 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e151 x1 x0)) : (d3 (op (d3 x1 x0) x0) x0) = (d3 (d2 x0 x1) x0)))
  have e188 : ∀ (x0 : M), (d3 x0 (i1 x0 x0)) = x0 := fun x0 => (((e173 x0 x0).symm : (d3 x0 (i1 x0 x0)) = (d2 (i1 x0 x0) x0)).trans ((e45 x0 x0) : (d2 (i1 x0 x0) x0) = x0))
  have e197 : ∀ (x0 x1 x2 : M), (i2 (d3 x0 x1) (i1 (d3 (d2 x1 x0) x1) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d3 x0 x1) (i1 h x2) x1)) (e175 x1 x0).symm) : (i2 (d3 x0 x1) (i1 (d3 (d2 x1 x0) x1) x2) x1) = (i2 (d3 x0 x1) (i1 (d2 x1 (d3 x0 x1)) x2) x1)).trans ((e89 (d3 x0 x1) x1 x2) : (i2 (d3 x0 x1) (i1 (d2 x1 (d3 x0 x1)) x2) x1) = x2))
  obtain ⟨d7, e1002⟩ : ∃ d7 : M → M → M → M, ∀ (x0 x1 x2 : M), (d7 x0 x1 x2) = (i1 (d3 (d2 x2 x1) x2) x0) := ⟨fun x0 x1 x2 => (i1 (d3 (d2 x2 x1) x2) x0), fun x0 x1 x2 => rfl⟩
  have e1004 : ∀ (x0 x1 x2 : M), (i2 (d3 x0 x1) (d7 x2 x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d3 x0 x1) h x1)) (e1002 x2 x0 x1)) : (i2 (d3 x0 x1) (d7 x2 x0 x1) x1) = (i2 (d3 x0 x1) (i1 (d3 (d2 x1 x0) x1) x2) x1)).trans ((e197 x0 x1 x2) : (i2 (d3 x0 x1) (i1 (d3 (d2 x1 x0) x1) x2) x1) = x2))
  have e1019 : ∀ (x0 x1 : M), (d2 (d7 x0 x1 (i1 x1 x1)) x1) = x0 := fun x0 x1 => ((((e71 x1 (d7 x0 x1 (i1 x1 x1)) x1).symm : (d2 (d7 x0 x1 (i1 x1 x1)) x1) = (i2 x1 (d7 x0 x1 (i1 x1 x1)) (i1 x1 x1))).trans ((congrArg (fun (h : M) => (i2 h (d7 x0 x1 (i1 x1 x1)) (i1 x1 x1))) (e188 x1).symm) : (i2 x1 (d7 x0 x1 (i1 x1 x1)) (i1 x1 x1)) = (i2 (d3 x1 (i1 x1 x1)) (d7 x0 x1 (i1 x1 x1)) (i1 x1 x1)))).trans ((e1004 x1 (i1 x1 x1) x0) : (i2 (d3 x1 (i1 x1 x1)) (d7 x0 x1 (i1 x1 x1)) (i1 x1 x1)) = x0))
  obtain ⟨d8, e1054⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d7 x0 x1 (i1 x1 x1)) := ⟨fun x0 x1 => (d7 x0 x1 (i1 x1 x1)), fun x0 x1 => rfl⟩
  have e1056 : ∀ (x0 x1 : M), (d2 (d8 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1054 x0 x1)) : (d2 (d8 x0 x1) x1) = (d2 (d7 x0 x1 (i1 x1 x1)) x1)).trans ((e1019 x0 x1) : (d2 (d7 x0 x1 (i1 x1 x1)) x1) = x0))
  have e1076 : ∀ (x0 x1 : M), (i1 x0 x1) = (d8 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e1056 x1 x0).symm) : (i1 x0 x1) = (i1 x0 (d2 (d8 x1 x0) x0))).trans ((e44 x0 (d8 x1 x0)) : (i1 x0 (d2 (d8 x1 x0) x0)) = (d8 x1 x0)))
  have e1077 : ∀ (x0 x1 : M), (op x0 (d8 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d8 x0 x1))) (e1056 x0 x1).symm) : (op x0 (d8 x0 x1)) = (op (d2 (d8 x0 x1) x1) (d8 x0 x1))).trans ((e48 (d8 x0 x1) x1) : (op (d2 (d8 x0 x1) x1) (d8 x0 x1)) = x1))
  have e1078 : ∀ (x0 x1 x2 : M), (i1 x0 (i2 x1 x2 (d8 x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (i2 x1 x2 (d8 x0 x1)))) (e1056 x0 x1).symm) : (i1 x0 (i2 x1 x2 (d8 x0 x1))) = (i1 (d2 (d8 x0 x1) x1) (i2 x1 x2 (d8 x0 x1)))).trans ((e78 (d8 x0 x1) x1 x2) : (i1 (d2 (d8 x0 x1) x1) (i2 x1 x2 (d8 x0 x1))) = x2))
  have e1124 : ∀ (x0 x1 : M), (d2 (d7 x0 x1 (d8 x1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d7 x0 x1 h) x1)) (e1076 x1 x1).symm) : (d2 (d7 x0 x1 (d8 x1 x1)) x1) = (d2 (d7 x0 x1 (i1 x1 x1)) x1)).trans ((e1019 x0 x1) : (d2 (d7 x0 x1 (i1 x1 x1)) x1) = x0))
  have e1145 : ∀ (x0 x1 x2 : M), (d8 (i2 x0 x1 (d8 x2 x0)) x2) = x1 := fun x0 x1 x2 => (((e1076 x2 (i2 x0 x1 (d8 x2 x0))).symm : (d8 (i2 x0 x1 (d8 x2 x0)) x2) = (i1 x2 (i2 x0 x1 (d8 x2 x0)))).trans ((e1078 x2 x0 x1) : (i1 x2 (i2 x0 x1 (d8 x2 x0))) = x1))
  obtain ⟨d9, e1147⟩ : ∃ d9 : M → M → M, ∀ (x0 x1 : M), (d9 x0 x1) = (i2 x0 x0 (d8 x1 x0)) := ⟨fun x0 x1 => (i2 x0 x0 (d8 x1 x0)), fun x0 x1 => rfl⟩
  have e1149 : ∀ (x0 x1 : M), (d8 (d9 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d8 h x1)) (e1147 x0 x1)) : (d8 (d9 x0 x1) x1) = (d8 (i2 x0 x0 (d8 x1 x0)) x1)).trans ((e1145 x0 x0 x1) : (d8 (i2 x0 x0 (d8 x1 x0)) x1) = x0))
  have e1155 : ∀ (x0 x1 : M), (d2 x0 x1) = (d9 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1149 x0 x1).symm) : (d2 x0 x1) = (d2 (d8 (d9 x0 x1) x1) x1)).trans ((e1056 (d9 x0 x1) x1) : (d2 (d8 (d9 x0 x1) x1) x1) = (d9 x0 x1)))
  have e1156 : ∀ (x0 x1 : M), (op (d9 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d9 x0 x1) h)) (e1149 x0 x1).symm) : (op (d9 x0 x1) x0) = (op (d9 x0 x1) (d8 (d9 x0 x1) x1))).trans ((e1077 (d9 x0 x1) x1) : (op (d9 x0 x1) (d8 (d9 x0 x1) x1)) = x1))
  have e1196 : ∀ (x0 x1 : M), (d9 (d7 x0 x1 (d8 x1 x1)) x1) = x0 := fun x0 x1 => (((e1155 (d7 x0 x1 (d8 x1 x1)) x1).symm : (d9 (d7 x0 x1 (d8 x1 x1)) x1) = (d2 (d7 x0 x1 (d8 x1 x1)) x1)).trans ((e1124 x0 x1) : (d2 (d7 x0 x1 (d8 x1 x1)) x1) = x0))
  obtain ⟨d10, e1198⟩ : ∃ d10 : M → M → M, ∀ (x0 x1 : M), (d10 x0 x1) = (d7 x0 x1 (d8 x1 x1)) := ⟨fun x0 x1 => (d7 x0 x1 (d8 x1 x1)), fun x0 x1 => rfl⟩
  have e1200 : ∀ (x0 x1 : M), (d9 (d10 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d9 h x1)) (e1198 x0 x1)) : (d9 (d10 x0 x1) x1) = (d9 (d7 x0 x1 (d8 x1 x1)) x1)).trans ((e1196 x0 x1) : (d9 (d7 x0 x1 (d8 x1 x1)) x1) = x0))
  have e2199 : ∀ (x0 x1 x3 : M), (op x1 (op x1 (op (op (op (op x0 x1) x3) x1) x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) h) x1) x1)) (fun (h : M) => ⟨(op x1 (op x1 h)), (e140 x0 x1 h)⟩) (op x1 (op x1 (op (op (op (op x0 x1) x3) x1) x1))) x3 (e140 x0 x1 (op (op (op (op x0 x1) x3) x1) x1))
  have e2200 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 x0) x2) x0) x0))) = x2 := fun x0 x1 x2 => ((e2199 x1 x0 x2) : (op x0 (op x0 (op (op (op (op x1 x0) x2) x0) x0))) = x2)
  have e2201 : ∀ (x0 x1 x3 : M), (op x1 (op (op (op (op x0 x1) (op x1 x3)) x1) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) (op x1 h)) x1) x1)) (fun (h : M) => ⟨(op x1 h), (e140 x0 x1 h)⟩) (op x1 (op (op (op (op x0 x1) (op x1 x3)) x1) x1)) x3 (e140 x0 x1 (op (op (op (op x0 x1) (op x1 x3)) x1) x1))
  have e2202 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x1 x0) (op x0 x2)) x0) x0)) = x2 := fun x0 x1 x2 => ((e2201 x1 x0 x2) : (op x0 (op (op (op (op x1 x0) (op x0 x2)) x0) x0)) = x2)
  have e2354 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op x1 x0) x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op h x0) x0)))) (e140 x0 x0 x1).symm) : (op x0 (op x0 (op (op x1 x0) x0))) = (op x0 (op x0 (op (op (op (op (op (op x0 x0) (op x0 (op x0 x1))) x0) x0) x0) x0)))).trans ((e2200 x0 (op (op x0 x0) (op x0 (op x0 x1))) x0) : (op x0 (op x0 (op (op (op (op (op (op x0 x0) (op x0 (op x0 x1))) x0) x0) x0) x0))) = x0))
  have e2431 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e2202 x0 x0 x1).symm) : (op x0 x1) = (op x0 (op x0 (op (op (op (op x0 x0) (op x0 x1)) x0) x0)))).trans ((e2354 x0 (op (op x0 x0) (op x0 x1))) : (op x0 (op x0 (op (op (op (op x0 x0) (op x0 x1)) x0) x0))) = x0))
  have e2435 : ∀ (x0 x1 : M), (d9 x0 x1) = x1 := fun x0 x1 => (((e2431 (d9 x0 x1) x0).symm : (d9 x0 x1) = (op (d9 x0 x1) x0)).trans ((e1156 x0 x1) : (op (d9 x0 x1) x0) = x1))
  have e2436 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e2435 (d10 x1 x0) x0).symm : x0 = (d9 (d10 x1 x0) x0)).trans ((e1200 x1 x0) : (d9 (d10 x1 x0) x0) = x1))
  intro ua ub
  exact (e2436 ua ua).symm.trans (e2436 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 (op x1 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

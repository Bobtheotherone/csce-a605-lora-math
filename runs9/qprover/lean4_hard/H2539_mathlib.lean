import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) (op x1 x0)) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) (op x1 x0)) x1) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 x3)) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 x3)) x0) x0) x0) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op (op c910 (op (op c910 c900) c900)) (op c910 c900)) c910) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 (op (op c910 c900) c900)) h) c910) c910) c910)) s2_4) : (op (op (op (op (op c910 (op (op c910 c900) c900)) (op c910 c900)) c910) c910) c910) = (op (op (op (op (op c910 (op (op c910 c900) c900)) (op c910 c901)) c910) c910) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op (op c910 (op (op c910 c900) c900)) (op c910 c901)) c910) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) c911) = (op (op c901 c910) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 x3)) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 x3)) x0) x0) x0) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) (op x0 x2)) x0) x0) x0)) (s4_6 (op x0 x0) x1).symm) : (op (op (op (op (op x0 x1) (op x0 x2)) x0) x0) x0) = (op (op (op (op (op x0 (op (op x0 x0) (i1 x1 (op x0 x0)))) (op x0 x2)) x0) x0) x0)).trans ((s4_5 x0 x0 (i1 x1 (op x0 x0)) x2) : (op (op (op (op (op x0 (op (op x0 x0) (i1 x1 (op x0 x0)))) (op x0 x2)) x0) x0) x0) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h (op x1 x2)) x1) x1) x1)) (s4_6 x1 x0).symm) : (op (op (op (op x0 (op x1 x2)) x1) x1) x1) = (op (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) x1) x1)).trans ((s4_10 x1 (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) x1) x1) = x2))
    have s4_25 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (s4_17 x0 (op x1 x2) x0).symm) : (op (op (op x0 x1) x1) x1) = (op (op (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) (op x1 x2)) x1) x1) x1)).trans ((s4_17 (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1 x2) : (op (op (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) (op x1 x2)) x1) x1) x1) = x2))
    exact (((s4_25 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s4_25 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x1) x2) x1 x2) x0 (e4 x1 x2 (op (op x0 x1) x2))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 x3)) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 x3)) x0) x0) x0) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (op (i2 x0 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) x2) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 x1) x2) x1 x2) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i1 x0 (op (i2 x0 x1 x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (i2 x0 x1 x2) x1))) (e9 x0 x1 x2).symm) : (i1 x0 (op (i2 x0 x1 x2) x1)) = (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1))).trans ((e8 (op (i2 x0 x1 x2) x1) x2) : (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1)) = x2))
  have e38 : ∀ (x0 x1 x2 : M), (i2 (op x0 x1) (i1 x0 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op h x1) (i1 x0 x2) x1)) (e7 x2 x0).symm) : (i2 (op x0 x1) (i1 x0 x2) x1) = (i2 (op (op x2 (i1 x0 x2)) x1) (i1 x0 x2) x1)).trans ((e10 x2 (i1 x0 x2) x1) : (i2 (op (op x2 (i1 x0 x2)) x1) (i1 x0 x2) x1) = x2))
  have e41 : ∀ (x0 x1 x3 : M), (op (i2 x0 x1 (i1 x0 x3)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (i2 x0 x1 h) x1), (e20 x0 x1 h)⟩) (op (i2 x0 x1 (i1 x0 x3)) x1) x3 (e20 x0 x1 (i1 x0 x3))
  obtain ⟨d2, e42⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e42 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (i2 x0 x1 x1) x1))).trans ((e20 x0 x1 x1) : (i1 x0 (op (i2 x0 x1 x1) x1)) = x1))
  have e45 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e42 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e41 x0 (i1 x0 x1) x1) : (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e44 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i1 x1 (d2 x0 x1)))).trans ((e7 (d2 x0 x1) x1) : (op (d2 x0 x1) (i1 x1 (d2 x0 x1))) = x1))
  have e60 : ∀ (x0 x1 x2 : M), (i2 (op x0 x1) x2 x1) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op h x1) x2 x1)) (e48 x2 x0).symm) : (i2 (op x0 x1) x2 x1) = (i2 (op (op (d2 x2 x0) x2) x1) x2 x1)).trans ((e10 (d2 x2 x0) x2 x1) : (i2 (op (op (d2 x2 x0) x2) x1) x2 x1) = (d2 x2 x0)))
  have e89 : ∀ (x0 x1 x2 : M), (i2 x0 (i1 (d2 x1 x0) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (i1 (d2 x1 x0) x2) x1)) (e48 x1 x0).symm) : (i2 x0 (i1 (d2 x1 x0) x2) x1) = (i2 (op (d2 x1 x0) x1) (i1 (d2 x1 x0) x2) x1)).trans ((e38 (d2 x1 x0) x1 x2) : (i2 (op (d2 x1 x0) x1) (i1 (d2 x1 x0) x2) x1) = x2))
  have e132 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 (op x4 x0))) x0) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op (op x0 x1) x2)) (op x0 h)) x0) x0), (e6 x0 x1 x2 h)⟩) (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 (op x4 x0))) x0) x0) x4 (e6 x0 x1 x2 (op x4 x0))
  have e133 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 (op x3 x0))) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e132 x0 x1 x2 x3) : (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 (op x3 x0))) x0) x0) = x3)
  obtain ⟨d3, e135⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 (op (op x1 x0) x0)) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op (op x1 x0) x0)) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e137 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e135 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op (op (op x1 (op (op x1 x0) x0)) (op x1 x0)) x1) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op (op x1 (op (op x1 x0) x0)) (op x1 x0)) x1) x1) x1) = x0))
  obtain ⟨d5, e186⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op (op x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e187 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x1) = (d5 x0 x1) := fun x0 x1 => ((e186 x0 x1).symm : (op (op (op x0 x1) x1) x1) = (d5 x0 x1))
  have e212 : ∀ (x0 x1 : M), (i1 (d5 x0 x1) (op (op x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x0 x1) x1))) (e187 x0 x1).symm) : (i1 (d5 x0 x1) (op (op x0 x1) x1)) = (i1 (op (op (op x0 x1) x1) x1) (op (op x0 x1) x1))).trans ((e8 (op (op x0 x1) x1) x1) : (i1 (op (op (op x0 x1) x1) x1) (op (op x0 x1) x1)) = x1))
  have e213 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d5 (d2 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e48 x1 x0).symm) : (op (op x0 x1) x1) = (op (op (op (d2 x1 x0) x1) x1) x1)).trans ((e187 (d2 x1 x0) x1) : (op (op (op (d2 x1 x0) x1) x1) x1) = (d5 (d2 x1 x0) x1)))
  have e217 : ∀ (x0 x1 : M), (d5 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e187 (d3 x0 x1) x1).symm : (d5 (d3 x0 x1) x1) = (op (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e137 x0 x1)) : (op (op (op (d3 x0 x1) x1) x1) x1) = (op x0 x1)))
  have e223 : ∀ (x0 x1 : M), (op (d5 x0 x1) x1) = (d5 (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e187 x0 x1).symm) : (op (d5 x0 x1) x1) = (op (op (op (op x0 x1) x1) x1) x1)).trans ((e187 (op x0 x1) x1) : (op (op (op (op x0 x1) x1) x1) x1) = (d5 (op x0 x1) x1)))
  have e303 : ∀ (x0 x1 : M), (i1 (d5 x0 x1) (d5 (d2 x1 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d5 x0 x1) h)) (e213 x0 x1).symm) : (i1 (d5 x0 x1) (d5 (d2 x1 x0) x1)) = (i1 (d5 x0 x1) (op (op x0 x1) x1))).trans ((e212 x0 x1) : (i1 (d5 x0 x1) (op (op x0 x1) x1)) = x1))
  have e305 : ∀ (x0 x1 : M), (d2 x0 (d5 x1 x0)) = (d5 (d2 x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d5 x1 x0))) (e303 x1 x0).symm) : (d2 x0 (d5 x1 x0)) = (d2 (i1 (d5 x1 x0) (d5 (d2 x0 x1) x0)) (d5 x1 x0))).trans ((e45 (d5 x1 x0) (d5 (d2 x0 x1) x0)) : (d2 (i1 (d5 x1 x0) (d5 (d2 x0 x1) x0)) (d5 x1 x0)) = (d5 (d2 x0 x1) x0)))
  have e358 : ∀ (x0 x1 x2 : M), (i2 (d5 x0 x1) (i1 (d5 (d2 x1 x0) x1) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d5 x0 x1) (i1 h x2) x1)) (e305 x1 x0).symm) : (i2 (d5 x0 x1) (i1 (d5 (d2 x1 x0) x1) x2) x1) = (i2 (d5 x0 x1) (i1 (d2 x1 (d5 x0 x1)) x2) x1)).trans ((e89 (d5 x0 x1) x1 x2) : (i2 (d5 x0 x1) (i1 (d2 x1 (d5 x0 x1)) x2) x1) = x2))
  obtain ⟨d9, e1558⟩ : ∃ d9 : M → M → M → M, ∀ (x0 x1 x2 : M), (d9 x0 x1 x2) = (i1 (d5 (d2 x2 x1) x2) x0) := ⟨fun x0 x1 x2 => (i1 (d5 (d2 x2 x1) x2) x0), fun x0 x1 x2 => rfl⟩
  have e1560 : ∀ (x0 x1 x2 : M), (i2 (d5 x0 x1) (d9 x2 x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d5 x0 x1) h x1)) (e1558 x2 x0 x1)) : (i2 (d5 x0 x1) (d9 x2 x0 x1) x1) = (i2 (d5 x0 x1) (i1 (d5 (d2 x1 x0) x1) x2) x1)).trans ((e358 x0 x1 x2) : (i2 (d5 x0 x1) (i1 (d5 (d2 x1 x0) x1) x2) x1) = x2))
  have e1579 : ∀ (x0 x1 x2 : M), (d2 (d9 x0 (d3 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => ((((e60 x1 x2 (d9 x0 (d3 x1 x2) x2)).symm : (d2 (d9 x0 (d3 x1 x2) x2) x1) = (i2 (op x1 x2) (d9 x0 (d3 x1 x2) x2) x2)).trans ((congrArg (fun (h : M) => (i2 h (d9 x0 (d3 x1 x2) x2) x2)) (e217 x1 x2).symm) : (i2 (op x1 x2) (d9 x0 (d3 x1 x2) x2) x2) = (i2 (d5 (d3 x1 x2) x2) (d9 x0 (d3 x1 x2) x2) x2))).trans ((e1560 (d3 x1 x2) x2 x0) : (i2 (d5 (d3 x1 x2) x2) (d9 x0 (d3 x1 x2) x2) x2) = x0))
  obtain ⟨d10, e1646⟩ : ∃ d10 : M → M → M, ∀ (x0 x1 : M), (d10 x0 x1) = (d9 x0 (d3 x1 x0) x0) := ⟨fun x0 x1 => (d9 x0 (d3 x1 x0) x0), fun x0 x1 => rfl⟩
  have e1648 : ∀ (x0 x1 : M), (d2 (d10 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1646 x0 x1)) : (d2 (d10 x0 x1) x1) = (d2 (d9 x0 (d3 x1 x0) x0) x1)).trans ((e1579 x0 x1 x0) : (d2 (d9 x0 (d3 x1 x0) x0) x1) = x0))
  have e1686 : ∀ (x0 x1 : M), (op x0 (d10 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d10 x0 x1))) (e1648 x0 x1).symm) : (op x0 (d10 x0 x1)) = (op (d2 (d10 x0 x1) x1) (d10 x0 x1))).trans ((e48 (d10 x0 x1) x1) : (op (d2 (d10 x0 x1) x1) (d10 x0 x1)) = x1))
  have e3364 : ∀ (x0 x1 x2 x3 : M), (d5 (d2 x0 (op (op x0 (op (op x0 x1) x2)) (op x0 (op x3 x0)))) x0) = x3 := fun x0 x1 x2 x3 => (((e213 (op (op x0 (op (op x0 x1) x2)) (op x0 (op x3 x0))) x0).symm : (d5 (d2 x0 (op (op x0 (op (op x0 x1) x2)) (op x0 (op x3 x0)))) x0) = (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 (op x3 x0))) x0) x0)).trans ((e133 x0 x1 x2 x3) : (op (op (op (op x0 (op (op x0 x1) x2)) (op x0 (op x3 x0))) x0) x0) = x3))
  have e3367 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op (op x0 x1) x2)) (op x0 (op (d5 (d2 x0 x4) x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (d5 (d2 x0 h) x0)) (fun (h : M) => ⟨(op (op x0 (op (op x0 x1) x2)) (op x0 (op h x0))), (e3364 x0 x1 x2 h)⟩) (op (op x0 (op (op x0 x1) x2)) (op x0 (op (d5 (d2 x0 x4) x0) x0))) x4 (e3364 x0 x1 x2 (d5 (d2 x0 x4) x0))
  have e3368 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 x1) x2)) (op x0 (d5 x3 x0))) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op x0 (op (op x0 x1) x2)) (op x0 (d5 h x0)))) (e48 x0 x3).symm) : (op (op x0 (op (op x0 x1) x2)) (op x0 (d5 x3 x0))) = (op (op x0 (op (op x0 x1) x2)) (op x0 (d5 (op (d2 x0 x3) x0) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op x0 x1) x2)) (op x0 h))) (e223 (d2 x0 x3) x0).symm) : (op (op x0 (op (op x0 x1) x2)) (op x0 (d5 (op (d2 x0 x3) x0) x0))) = (op (op x0 (op (op x0 x1) x2)) (op x0 (op (d5 (d2 x0 x3) x0) x0))))).trans ((e3367 x0 x1 x2 x3) : (op (op x0 (op (op x0 x1) x2)) (op x0 (op (d5 (d2 x0 x3) x0) x0))) = x3))
  have e3458 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d5 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d5 x2 x0)))) (e1686 (op x0 x0) x1).symm) : (op (op x0 x1) (op x0 (d5 x2 x0))) = (op (op x0 (op (op x0 x0) (d10 (op x0 x0) x1))) (op x0 (d5 x2 x0)))).trans ((e3368 x0 x0 (d10 (op x0 x0) x1) x2) : (op (op x0 (op (op x0 x0) (d10 (op x0 x0) x1))) (op x0 (d5 x2 x0))) = x2))
  have e3635 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d5 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (d5 x2 x1)))) (e1686 x1 x0).symm) : (op x0 (op x1 (d5 x2 x1))) = (op (op x1 (d10 x1 x0)) (op x1 (d5 x2 x1)))).trans ((e3458 x1 (d10 x1 x0) x2) : (op (op x1 (d10 x1 x0)) (op x1 (d5 x2 x1))) = x2))
  have e3669 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e48 (op x0 (d5 x1 x0)) x0).symm : x0 = (op (d2 (op x0 (d5 x1 x0)) x0) (op x0 (d5 x1 x0)))).trans ((e3635 (d2 (op x0 (d5 x1 x0)) x0) x0 x1) : (op (d2 (op x0 (d5 x1 x0)) x0) (op x0 (d5 x1 x0))) = x1))
  intro ua ub
  exact (e3669 ua ua).symm.trans (e3669 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x1 x2) x3)) (op x1 x0)) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

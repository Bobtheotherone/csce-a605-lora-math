import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x0) (op (op x2 x3) x0)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x0) (op (op x2 x3) x0)) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x2 x3) x1)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x1) (op (op x2 x3) x1)) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_7 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) h) (op x0 x1)) x0) x0)) (s2_3 x1 x2 x0 x0).symm) : (op (op (op (op (op x0 x1) x2) (op x0 x1)) x0) x0) = (op (op (op (op (op x0 x1) (op (op (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) x1)) (op x0 x1)) x0) x0)).trans ((s2_3 x0 x1 (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) : (op (op (op (op (op x0 x1) (op (op (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) x1)) (op x0 x1)) x0) x0) = x1))
    have s2_9 : c900 = c901 := (((((s2_7 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c900) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op h c900) (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) c900) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) c900) (op c910 c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) c900) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c901) c900) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) c900) (op c910 c901)) c910) c910))).trans ((s2_7 c910 c901 c900) : (op (op (op (op (op c910 c901) c900) (op c910 c901)) c910) c910) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) c910) = (op (op c901 c911) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x2 x3) x1)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x1) (op (op x2 x3) x1)) (op x0 x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) h) (op x0 x1)) x0) x0)) (s4_5 x1 x2 x0 x0).symm) : (op (op (op (op (op x0 x1) x2) (op x0 x1)) x0) x0) = (op (op (op (op (op x0 x1) (op (op (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) x1)) (op x0 x1)) x0) x0)).trans ((s4_5 x0 x1 (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) : (op (op (op (op (op x0 x1) (op (op (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) x1)) (op x0 x1)) x0) x0) = x1))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) x1)) (s4_6 (op x1 x2) x0).symm) : (op (op (op x0 (op x1 x2)) x1) x1) = (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) (op x1 x2)) x1) x1)).trans ((s4_16 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) (op x1 x2)) x1) x1) = x2))
    have s4_27 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_17 x0 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1)).trans ((s4_17 (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1 x2) : (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1) = x2))
    exact (((s4_27 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s4_27 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x2) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x2) x1) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x2) x1) x1 x2) x0 (e4 x1 x2 (op (op x0 x2) x1))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x2 x3) x1)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x1) (op (op x2 x3) x1)) (op x0 x1)) x0) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (op (i2 x0 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (op (i2 x0 x1 x2) x2) x1) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x2 x1) = x0 := fun x0 x1 x2 => ((e5 x0 x2 x1) : (i2 (op (op x0 x1) x2) x2 x1) = x0)
  have e13 : ∀ (x1 x2 x3 : M), (op (i2 (op x3 x1) x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (i2 h x1 x2) x2), (e9 h x1 x2)⟩) (op (i2 (op x3 x1) x1 x2) x2) x3 (e9 (op x3 x1) x1 x2)
  have e18 : ∀ (x0 x1 x2 : M), (op (i2 (op x0 x1) x1 x2) x2) = x0 := fun x0 x1 x2 => ((e13 x1 x2 x0) : (op (i2 (op x0 x1) x1 x2) x2) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i1 x0 (op (i2 x0 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (i2 x0 x1 x2) x2))) (e9 x0 x1 x2).symm) : (i1 x0 (op (i2 x0 x1 x2) x2)) = (i1 (op (op (i2 x0 x1 x2) x2) x1) (op (i2 x0 x1 x2) x2))).trans ((e8 (op (i2 x0 x1 x2) x2) x1) : (i1 (op (op (i2 x0 x1 x2) x2) x1) (op (i2 x0 x1 x2) x2)) = x1))
  have e29 : ∀ (x0 x1 x2 : M), (op (i2 x0 (i1 x0 x1) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 h (i1 x0 x1) x2) x2)) (e7 x1 x0).symm) : (op (i2 x0 (i1 x0 x1) x2) x2) = (op (i2 (op x1 (i1 x0 x1)) (i1 x0 x1) x2) x2)).trans ((e18 x1 (i1 x0 x1) x2) : (op (i2 (op x1 (i1 x0 x1)) (i1 x0 x1) x2) x2) = x1))
  have e30 : ∀ (x0 x1 x2 : M), (i1 x0 (i2 (op x0 x1) x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (i2 (op x0 x1) x1 x2))) (e18 x0 x1 x2).symm) : (i1 x0 (i2 (op x0 x1) x1 x2)) = (i1 (op (i2 (op x0 x1) x1 x2) x2) (i2 (op x0 x1) x1 x2))).trans ((e8 (i2 (op x0 x1) x1 x2) x2) : (i1 (op (i2 (op x0 x1) x1 x2) x2) (i2 (op x0 x1) x1 x2)) = x2))
  have e38 : ∀ (x0 x1 x2 : M), (i2 (op x0 x1) x1 (i1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op h x1) x1 (i1 x0 x2))) (e7 x2 x0).symm) : (i2 (op x0 x1) x1 (i1 x0 x2)) = (i2 (op (op x2 (i1 x0 x2)) x1) x1 (i1 x0 x2))).trans ((e10 x2 (i1 x0 x2) x1) : (i2 (op (op x2 (i1 x0 x2)) x1) x1 (i1 x0 x2)) = x2))
  have e41 : ∀ (x0 x2 x3 : M), (op (i2 x0 (i1 x0 x3) x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (i2 x0 h x2) x2), (e20 x0 h x2)⟩) (op (i2 x0 (i1 x0 x3) x2) x2) x3 (e20 x0 (i1 x0 x3) x2)
  obtain ⟨d2, e42⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e42 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (i2 x0 x1 x1) x1))).trans ((e20 x0 x1 x1) : (i1 x0 (op (i2 x0 x1 x1) x1)) = x1))
  have e45 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e42 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e41 x0 (i1 x0 x1) x1) : (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e44 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i1 x1 (d2 x0 x1)))).trans ((e7 (d2 x0 x1) x1) : (op (d2 x0 x1) (i1 x1 (d2 x0 x1))) = x1))
  have e51 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e8 x1 x0).symm) : (d2 x0 (op x1 x0)) = (d2 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e45 (op x1 x0) x1) : (d2 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e52 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) x2) = (d2 x1 x0) := fun x0 x1 x2 => (((e45 x0 (op (i2 x0 x1 x2) x2)).symm : (op (i2 x0 x1 x2) x2) = (d2 (i1 x0 (op (i2 x0 x1 x2) x2)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e20 x0 x1 x2)) : (d2 (i1 x0 (op (i2 x0 x1 x2) x2)) x0) = (d2 x1 x0)))
  have e71 : ∀ (x0 x1 x2 : M), (i2 x0 (i1 x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((e51 x2 (i2 x0 (i1 x0 x1) x2)).symm : (i2 x0 (i1 x0 x1) x2) = (d2 x2 (op (i2 x0 (i1 x0 x1) x2) x2))).trans ((congrArg (fun (h : M) => (d2 x2 h)) (e29 x0 x1 x2)) : (d2 x2 (op (i2 x0 (i1 x0 x1) x2) x2)) = (d2 x2 x1)))
  have e78 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) (i2 x1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (d2 x0 x1) (i2 h x0 x2))) (e48 x0 x1).symm) : (i1 (d2 x0 x1) (i2 x1 x0 x2)) = (i1 (d2 x0 x1) (i2 (op (d2 x0 x1) x0) x0 x2))).trans ((e30 (d2 x0 x1) x0 x2) : (i1 (d2 x0 x1) (i2 (op (d2 x0 x1) x0) x0 x2)) = x2))
  have e89 : ∀ (x0 x1 x2 : M), (i2 x0 x1 (i1 (d2 x1 x0) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 (i1 (d2 x1 x0) x2))) (e48 x1 x0).symm) : (i2 x0 x1 (i1 (d2 x1 x0) x2)) = (i2 (op (d2 x1 x0) x1) x1 (i1 (d2 x1 x0) x2))).trans ((e38 (d2 x1 x0) x1 x2) : (i2 (op (d2 x1 x0) x1) x1 (i1 (d2 x1 x0) x2)) = x2))
  have e93 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 x2)) = (i2 x2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e52 x2 x1 x0).symm) : (d2 x0 (d2 x1 x2)) = (d2 x0 (op (i2 x2 x1 x0) x0))).trans ((e51 x0 (i2 x2 x1 x0)) : (d2 x0 (op (i2 x2 x1 x0) x0)) = (i2 x2 x1 x0)))
  have e134 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op (op x4 x0) x0)) (op (op x2 x3) (op (op x4 x0) x0))) (op x0 (op (op x4 x0) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 h) (op (op x2 x3) h)) (op x0 h)), (e6 x0 h x2 x3)⟩) (op (op (op x0 (op (op x4 x0) x0)) (op (op x2 x3) (op (op x4 x0) x0))) (op x0 (op (op x4 x0) x0))) x4 (e6 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d3, e135⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x0) (op (op x0 x0) x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) (op (op x0 x0) x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e137 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e135 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op (op (op x1 x0) (op (op x0 x0) x0)) (op x1 x0)) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op (op x1 x0) (op (op x0 x0) x0)) (op x1 x0)) x1) x1) = x0))
  have e138 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e135 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op x0 x1) x1)) (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1)))).trans ((e134 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op x0 x1) x1)) (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1))) = x0))
  have e150 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) h) (op x0 x1)) x0) x0)) (e6 x1 x2 x0 x0).symm) : (op (op (op (op (op x0 x1) x2) (op x0 x1)) x0) x0) = (op (op (op (op (op x0 x1) (op (op (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) x1)) (op x0 x1)) x0) x0)).trans ((e6 x0 x1 (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) : (op (op (op (op (op x0 x1) (op (op (op (op (op x1 x2) (op (op x0 x0) x2)) (op x1 x2)) x1) x1)) (op x0 x1)) x0) x0) = x1))
  have e155 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x1 x0) := fun x0 x1 => (((e51 x1 (op (d3 x0 x1) x1)).symm : (op (d3 x0 x1) x1) = (d2 x1 (op (op (d3 x0 x1) x1) x1))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e137 x0 x1)) : (d2 x1 (op (op (d3 x0 x1) x1) x1)) = (d2 x1 x0)))
  have e160 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e48 x1 x0).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x1 x0) x1) x1) x1)).trans ((e138 (d2 x1 x0) x1) : (d3 (op (op (d2 x1 x0) x1) x1) x1) = (d2 x1 x0)))
  have e173 : ∀ (x0 x1 : M), (i2 x0 x1 x1) = (d3 x0 x1) := fun x0 x1 => ((((e93 x1 x1 x0).symm : (i2 x0 x1 x1) = (d2 x1 (d2 x1 x0))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e155 x0 x1).symm) : (d2 x1 (d2 x1 x0)) = (d2 x1 (op (d3 x0 x1) x1)))).trans ((e51 x1 (d3 x0 x1)) : (d2 x1 (op (d3 x0 x1) x1)) = (d3 x0 x1)))
  have e176 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = (d3 x0 (i1 x0 x1)) := fun x0 x1 => (((e71 x0 x1 (i1 x0 x1)).symm : (d2 (i1 x0 x1) x1) = (i2 x0 (i1 x0 x1) (i1 x0 x1))).trans ((e173 x0 (i1 x0 x1)) : (i2 x0 (i1 x0 x1) (i1 x0 x1)) = (d3 x0 (i1 x0 x1))))
  have e178 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = (d3 (d2 x0 x1) x0) := fun x0 x1 => (((e160 (d3 x1 x0) x0).symm : (d2 x0 (d3 x1 x0)) = (d3 (op (d3 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e155 x1 x0)) : (d3 (op (d3 x1 x0) x0) x0) = (d3 (d2 x0 x1) x0)))
  have e195 : ∀ (x0 : M), (d3 x0 (i1 x0 x0)) = x0 := fun x0 => (((e176 x0 x0).symm : (d3 x0 (i1 x0 x0)) = (d2 (i1 x0 x0) x0)).trans ((e45 x0 x0) : (d2 (i1 x0 x0) x0) = x0))
  have e204 : ∀ (x0 x1 x2 : M), (i2 (d3 x0 x1) x1 (i1 (d3 (d2 x1 x0) x1) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d3 x0 x1) x1 (i1 h x2))) (e178 x1 x0).symm) : (i2 (d3 x0 x1) x1 (i1 (d3 (d2 x1 x0) x1) x2)) = (i2 (d3 x0 x1) x1 (i1 (d2 x1 (d3 x0 x1)) x2))).trans ((e89 (d3 x0 x1) x1 x2) : (i2 (d3 x0 x1) x1 (i1 (d2 x1 (d3 x0 x1)) x2)) = x2))
  obtain ⟨d7, e1009⟩ : ∃ d7 : M → M → M → M, ∀ (x0 x1 x2 : M), (d7 x0 x1 x2) = (i1 (d3 (d2 x2 x1) x2) x0) := ⟨fun x0 x1 x2 => (i1 (d3 (d2 x2 x1) x2) x0), fun x0 x1 x2 => rfl⟩
  have e1011 : ∀ (x0 x1 x2 : M), (i2 (d3 x0 x1) x1 (d7 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d3 x0 x1) x1 h)) (e1009 x2 x0 x1)) : (i2 (d3 x0 x1) x1 (d7 x2 x0 x1)) = (i2 (d3 x0 x1) x1 (i1 (d3 (d2 x1 x0) x1) x2))).trans ((e204 x0 x1 x2) : (i2 (d3 x0 x1) x1 (i1 (d3 (d2 x1 x0) x1) x2)) = x2))
  have e1026 : ∀ (x0 x1 : M), (d2 (d7 x0 x1 (i1 x1 x1)) x1) = x0 := fun x0 x1 => ((((e71 x1 x1 (d7 x0 x1 (i1 x1 x1))).symm : (d2 (d7 x0 x1 (i1 x1 x1)) x1) = (i2 x1 (i1 x1 x1) (d7 x0 x1 (i1 x1 x1)))).trans ((congrArg (fun (h : M) => (i2 h (i1 x1 x1) (d7 x0 x1 (i1 x1 x1)))) (e195 x1).symm) : (i2 x1 (i1 x1 x1) (d7 x0 x1 (i1 x1 x1))) = (i2 (d3 x1 (i1 x1 x1)) (i1 x1 x1) (d7 x0 x1 (i1 x1 x1))))).trans ((e1011 x1 (i1 x1 x1) x0) : (i2 (d3 x1 (i1 x1 x1)) (i1 x1 x1) (d7 x0 x1 (i1 x1 x1))) = x0))
  obtain ⟨d8, e1061⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d7 x0 x1 (i1 x1 x1)) := ⟨fun x0 x1 => (d7 x0 x1 (i1 x1 x1)), fun x0 x1 => rfl⟩
  have e1063 : ∀ (x0 x1 : M), (d2 (d8 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1061 x0 x1)) : (d2 (d8 x0 x1) x1) = (d2 (d7 x0 x1 (i1 x1 x1)) x1)).trans ((e1026 x0 x1) : (d2 (d7 x0 x1 (i1 x1 x1)) x1) = x0))
  have e1083 : ∀ (x0 x1 : M), (i1 x0 x1) = (d8 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e1063 x1 x0).symm) : (i1 x0 x1) = (i1 x0 (d2 (d8 x1 x0) x0))).trans ((e44 x0 (d8 x1 x0)) : (i1 x0 (d2 (d8 x1 x0) x0)) = (d8 x1 x0)))
  have e1084 : ∀ (x0 x1 : M), (op x0 (d8 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d8 x0 x1))) (e1063 x0 x1).symm) : (op x0 (d8 x0 x1)) = (op (d2 (d8 x0 x1) x1) (d8 x0 x1))).trans ((e48 (d8 x0 x1) x1) : (op (d2 (d8 x0 x1) x1) (d8 x0 x1)) = x1))
  have e1085 : ∀ (x0 x1 x2 : M), (i1 x0 (i2 x1 (d8 x0 x1) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (i2 x1 (d8 x0 x1) x2))) (e1063 x0 x1).symm) : (i1 x0 (i2 x1 (d8 x0 x1) x2)) = (i1 (d2 (d8 x0 x1) x1) (i2 x1 (d8 x0 x1) x2))).trans ((e78 (d8 x0 x1) x1 x2) : (i1 (d2 (d8 x0 x1) x1) (i2 x1 (d8 x0 x1) x2)) = x2))
  have e1132 : ∀ (x0 x1 : M), (d2 (d7 x0 x1 (d8 x1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d7 x0 x1 h) x1)) (e1083 x1 x1).symm) : (d2 (d7 x0 x1 (d8 x1 x1)) x1) = (d2 (d7 x0 x1 (i1 x1 x1)) x1)).trans ((e1026 x0 x1) : (d2 (d7 x0 x1 (i1 x1 x1)) x1) = x0))
  have e1153 : ∀ (x0 x1 x2 : M), (d8 (i2 x0 (d8 x1 x0) x2) x1) = x2 := fun x0 x1 x2 => (((e1083 x1 (i2 x0 (d8 x1 x0) x2)).symm : (d8 (i2 x0 (d8 x1 x0) x2) x1) = (i1 x1 (i2 x0 (d8 x1 x0) x2))).trans ((e1085 x1 x0 x2) : (i1 x1 (i2 x0 (d8 x1 x0) x2)) = x2))
  obtain ⟨d9, e1155⟩ : ∃ d9 : M → M → M, ∀ (x0 x1 : M), (d9 x0 x1) = (i2 x0 (d8 x1 x0) x0) := ⟨fun x0 x1 => (i2 x0 (d8 x1 x0) x0), fun x0 x1 => rfl⟩
  have e1157 : ∀ (x0 x1 : M), (d8 (d9 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d8 h x1)) (e1155 x0 x1)) : (d8 (d9 x0 x1) x1) = (d8 (i2 x0 (d8 x1 x0) x0) x1)).trans ((e1153 x0 x1 x0) : (d8 (i2 x0 (d8 x1 x0) x0) x1) = x0))
  have e1163 : ∀ (x0 x1 : M), (d2 x0 x1) = (d9 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1157 x0 x1).symm) : (d2 x0 x1) = (d2 (d8 (d9 x0 x1) x1) x1)).trans ((e1063 (d9 x0 x1) x1) : (d2 (d8 (d9 x0 x1) x1) x1) = (d9 x0 x1)))
  have e1164 : ∀ (x0 x1 : M), (op (d9 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d9 x0 x1) h)) (e1157 x0 x1).symm) : (op (d9 x0 x1) x0) = (op (d9 x0 x1) (d8 (d9 x0 x1) x1))).trans ((e1084 (d9 x0 x1) x1) : (op (d9 x0 x1) (d8 (d9 x0 x1) x1)) = x1))
  have e1204 : ∀ (x0 x1 : M), (d9 (d7 x0 x1 (d8 x1 x1)) x1) = x0 := fun x0 x1 => (((e1163 (d7 x0 x1 (d8 x1 x1)) x1).symm : (d9 (d7 x0 x1 (d8 x1 x1)) x1) = (d2 (d7 x0 x1 (d8 x1 x1)) x1)).trans ((e1132 x0 x1) : (d2 (d7 x0 x1 (d8 x1 x1)) x1) = x0))
  obtain ⟨d10, e1206⟩ : ∃ d10 : M → M → M, ∀ (x0 x1 : M), (d10 x0 x1) = (d7 x0 x1 (d8 x1 x1)) := ⟨fun x0 x1 => (d7 x0 x1 (d8 x1 x1)), fun x0 x1 => rfl⟩
  have e1208 : ∀ (x0 x1 : M), (d9 (d10 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d9 h x1)) (e1206 x0 x1)) : (d9 (d10 x0 x1) x1) = (d9 (d7 x0 x1 (d8 x1 x1)) x1)).trans ((e1204 x0 x1) : (d9 (d7 x0 x1 (d8 x1 x1)) x1) = x0))
  have e1215 : ∀ (x0 x1 : M), (op x0 (d10 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d10 x0 x1))) (e1208 x0 x1).symm) : (op x0 (d10 x0 x1)) = (op (d9 (d10 x0 x1) x1) (d10 x0 x1))).trans ((e1164 (d10 x0 x1) x1) : (op (d9 (d10 x0 x1) x1) (d10 x0 x1)) = x1))
  have e2225 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) x1)) (e1215 (op x1 x2) x0).symm) : (op (op (op x0 (op x1 x2)) x1) x1) = (op (op (op (op (op x1 x2) (d10 (op x1 x2) x0)) (op x1 x2)) x1) x1)).trans ((e150 x1 x2 (d10 (op x1 x2) x0)) : (op (op (op (op (op x1 x2) (d10 (op x1 x2) x0)) (op x1 x2)) x1) x1) = x2))
  have e2259 : ∀ (x0 x1 x2 x3 : M), (op (op (d9 x0 x1) x2) x2) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op h x2) x2)) (e1163 x0 x1).symm) : (op (op (d9 x0 x1) x2) x2) = (op (op (d2 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (op (op h x2) x2)) (e52 x1 x0 (op x2 x3)).symm) : (op (op (d2 x0 x1) x2) x2) = (op (op (op (i2 x1 x0 (op x2 x3)) (op x2 x3)) x2) x2))).trans ((e2225 (i2 x1 x0 (op x2 x3)) x2 x3) : (op (op (op (i2 x1 x0 (op x2 x3)) (op x2 x3)) x2) x2) = x3))
  intro ua ub
  exact (e2259 ua ua ua ua).symm.trans (e2259 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 (op x2 x3)) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 (op x2 x3)) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

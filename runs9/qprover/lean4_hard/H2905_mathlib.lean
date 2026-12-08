import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op (op x2 x1) x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op (op x2 x1) x1)) (op x1 x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c910) (op (op c900 c910) c910)) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c910) (op (op c900 c910) c910)) h) c910)) s2_4) : (op (op (op (op c910 c910) (op (op c900 c910) c910)) (op c910 c900)) c910) = (op (op (op (op c910 c910) (op (op c900 c910) c910)) (op c910 c901)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c910) (op (op c900 c910) c910)) (op c910 c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c910) = (op (op c901 c910) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) (op h x0)) (op x0 x2)) x0)) (s4_5 x0 x0 x1).symm) : (op (op (op (op x0 x0) (op x1 x0)) (op x0 x2)) x0) = (op (op (op (op x0 x0) (op (op (op (op (op x0 x0) (op (op x0 x0) x0)) (op x0 x1)) x0) x0)) (op x0 x2)) x0)).trans ((s4_5 x0 (op (op (op x0 x0) (op (op x0 x0) x0)) (op x0 x1)) x2) : (op (op (op (op x0 x0) (op (op (op (op (op x0 x0) (op (op x0 x0) x0)) (op x0 x1)) x0) x0)) (op x0 x2)) x0) = x2))
    have s4_19 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) (op x0 x2)) x0)) (s4_14 x0 x0 x1).symm) : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = (op (op (op (op x0 x0) (op (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) x0)) (op x0 x2)) x0)).trans ((s4_14 x0 (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) x2) : (op (op (op (op x0 x0) (op (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) x0)) (op x0 x2)) x0) = x2))
    have s4_20 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s4_6 (op x1 x1) x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1)).trans ((s4_19 x1 (i1 x0 (op x1 x1)) x2) : (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) = x2))
    have s4_28 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s4_20 x0 (op x1 x2) x0).symm) : (op x0 x1) = (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1)).trans ((s4_20 (op x0 (op (op x1 x2) x0)) x1 x2) : (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1) = x2))
    exact (((s4_28 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_28 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x1) x1) x0 (e4 x1 (op (op x0 x1) x1))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_10 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) x1) = x0)
    have s6_11 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x1) x1) = x0)
    have s6_15 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = (i2 (op x0 x1) x1) := fun x0 x1 => (((s6_11 (op (i2 x0 x1) x1) x1).symm : (op (i2 x0 x1) x1) = (i2 (op (op (op (i2 x0 x1) x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i2 (op h x1) x1)) (s6_10 x0 x1)) : (i2 (op (op (op (i2 x0 x1) x1) x1) x1) x1) = (i2 (op x0 x1) x1)))
    have s6_38 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) (op x0 x2)) x0)) (s6_11 x1 x0).symm) : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = (op (op (op (op x0 x0) (i2 (op (op x1 x0) x0) x0)) (op x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) (op x0 x2)) x0)) (s6_15 (op x1 x0) x0).symm) : (op (op (op (op x0 x0) (i2 (op (op x1 x0) x0) x0)) (op x0 x2)) x0) = (op (op (op (op x0 x0) (op (i2 (op x1 x0) x0) x0)) (op x0 x2)) x0))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x0) (op h x0)) (op x0 x2)) x0)) (s6_15 x1 x0).symm) : (op (op (op (op x0 x0) (op (i2 (op x1 x0) x0) x0)) (op x0 x2)) x0) = (op (op (op (op x0 x0) (op (op (i2 x1 x0) x0) x0)) (op x0 x2)) x0))).trans ((s6_7 x0 (i2 x1 x0) x2) : (op (op (op (op x0 x0) (op (op (i2 x1 x0) x0) x0)) (op x0 x2)) x0) = x2))
    have s6_45 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s6_8 (op x1 x1) x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1)).trans ((s6_38 x1 (i1 x0 (op x1 x1)) x2) : (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) = x2))
    have s6_66 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_45 x0 (op x1 x2) x0).symm) : (op x0 x1) = (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1)).trans ((s6_45 (op x0 (op (op x1 x2) x0)) x1 x2) : (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1) = x2))
    exact (((s6_66 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_66 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x0) x0) x1) x0 (e6 x1 (op (op x1 x0) x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2)
  have e15 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e17 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) x1) = x0)
  have e18 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x1) x1) = x0)
  have e19 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x1) x1) x0) = x1)
  have e29 : ∀ (x1 x2 : M), (op (i2 (op x2 x1) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (i2 h x1) x1), (e17 h x1)⟩) (op (i2 (op x2 x1) x1) x1) x2 (e17 (op x2 x1) x1)
  have e30 : ∀ (x0 x1 : M), (op (i2 (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e29 x1 x0) : (op (i2 (op x0 x1) x1) x1) = x0)
  have e32 : ∀ (x0 x1 : M), (i1 x0 (op (i2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (i2 x0 x1) x1))) (e17 x0 x1).symm) : (i1 x0 (op (i2 x0 x1) x1)) = (i1 (op (op (i2 x0 x1) x1) x1) (op (i2 x0 x1) x1))).trans ((e16 (op (i2 x0 x1) x1) x1) : (i1 (op (op (i2 x0 x1) x1) x1) (op (i2 x0 x1) x1)) = x1))
  have e35 : ∀ (x0 x1 : M), (i1 x0 (i2 (op x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i2 (op x0 x1) x1))) (e30 x0 x1).symm) : (i1 x0 (i2 (op x0 x1) x1)) = (i1 (op (i2 (op x0 x1) x1) x1) (i2 (op x0 x1) x1))).trans ((e16 (i2 (op x0 x1) x1) x1) : (i1 (op (i2 (op x0 x1) x1) x1) (i2 (op x0 x1) x1)) = x1))
  have e36 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = (i2 (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i2 h x1) x1)) (e30 x0 x1).symm) : (op (i2 x0 x1) x1) = (op (i2 (op (i2 (op x0 x1) x1) x1) x1) x1)).trans ((e30 (i2 (op x0 x1) x1) x1) : (op (i2 (op (i2 (op x0 x1) x1) x1) x1) x1) = (i2 (op x0 x1) x1)))
  have e37 : ∀ (x0 x1 : M), (i2 (op x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h (i1 x0 x1)) (i1 x0 x1))) (e15 x1 x0).symm) : (i2 (op x0 (i1 x0 x1)) (i1 x0 x1)) = (i2 (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (i1 x0 x1))).trans ((e18 x1 (i1 x0 x1)) : (i2 (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e40 : ∀ (x0 x1 : M), (i3 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i2 x0 x1))) (e17 x0 x1).symm) : (i3 x0 (i2 x0 x1)) = (i3 (op (op (i2 x0 x1) x1) x1) (i2 x0 x1))).trans ((e20 (i2 x0 x1) x1) : (i3 (op (op (i2 x0 x1) x1) x1) (i2 x0 x1)) = x1))
  have e43 : ∀ (x0 x2 : M), (i2 x0 (i3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 x0 h)) (fun (h : M) => ⟨(i2 x0 h), (e40 x0 h)⟩) (i2 x0 (i3 x0 x2)) x2 (e40 x0 (i3 x0 x2))
  have e44 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 x1)) = x1 := fun x0 x1 => ((e43 x0 x1) : (i2 x0 (i3 x0 x1)) = x1)
  have e47 : ∀ (x0 x1 : M), (i1 x0 (op x1 (i3 x0 x1))) = (i3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 (op h (i3 x0 x1)))) (e44 x0 x1).symm) : (i1 x0 (op x1 (i3 x0 x1))) = (i1 x0 (op (i2 x0 (i3 x0 x1)) (i3 x0 x1)))).trans ((e32 x0 (i3 x0 x1)) : (i1 x0 (op (i2 x0 (i3 x0 x1)) (i3 x0 x1))) = (i3 x0 x1)))
  have e56 : ∀ (x0 : M), (i2 x0 (i1 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h (i1 x0 x0))) (e15 x0 x0).symm) : (i2 x0 (i1 x0 x0)) = (i2 (op x0 (i1 x0 x0)) (i1 x0 x0))).trans ((e37 x0 x0) : (i2 (op x0 (i1 x0 x0)) (i1 x0 x0)) = x0))
  have e57 : ∀ (x0 : M), (i1 x0 x0) = (i3 x0 x0) := fun x0 => (((e40 x0 (i1 x0 x0)).symm : (i1 x0 x0) = (i3 x0 (i2 x0 (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e56 x0)) : (i3 x0 (i2 x0 (i1 x0 x0))) = (i3 x0 x0)))
  have e58 : ∀ (x0 : M), (op x0 (i3 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e57 x0).symm) : (op x0 (i3 x0 x0)) = (op x0 (i1 x0 x0))).trans ((e15 x0 x0) : (op x0 (i1 x0 x0)) = x0))
  obtain ⟨d1, e63⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op (op x1 x0) x0)) := ⟨fun x0 x1 => (op (op x0 x0) (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e64 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op x1 x0) x0)) = (d1 x0 x1) := fun x0 x1 => ((e63 x0 x1).symm : (op (op x0 x0) (op (op x1 x0) x0)) = (d1 x0 x1))
  have e81 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0 (i2 x1 x0)) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e18 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (i2 (op (op x1 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (e36 (op x1 x0) x0).symm) : (op (op x0 x0) (i2 (op (op x1 x0) x0) x0)) = (op (op x0 x0) (op (i2 (op x1 x0) x0) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op h x0))) (e36 x1 x0).symm) : (op (op x0 x0) (op (i2 (op x1 x0) x0) x0)) = (op (op x0 x0) (op (op (i2 x1 x0) x0) x0)))).trans ((e64 x0 (i2 x1 x0)) : (op (op x0 x0) (op (op (i2 x1 x0) x0) x0)) = (d1 x0 (i2 x1 x0))))
  have e87 : ∀ (x0 x1 : M), (d1 x0 (i2 (i1 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => (((e81 x0 (i1 x1 (op x0 x0))).symm : (d1 x0 (i2 (i1 x1 (op x0 x0)) x0)) = (op (op x0 x0) (i1 x1 (op x0 x0)))).trans ((e15 (op x0 x0) x1) : (op (op x0 x0) (i1 x1 (op x0 x0))) = x1))
  have e93 : ∀ (x0 x1 : M), (i1 (op x0 x0) (i2 (d1 x0 (i2 x1 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 x0) (i2 h x1))) (e81 x0 x1).symm) : (i1 (op x0 x0) (i2 (d1 x0 (i2 x1 x0)) x1)) = (i1 (op x0 x0) (i2 (op (op x0 x0) x1) x1))).trans ((e35 (op x0 x0) x1) : (i1 (op x0 x0) (i2 (op (op x0 x0) x1) x1)) = x1))
  have e107 : ∀ (x0 x2 : M), (i2 (i1 (d1 x0 x2) (op x0 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(i2 (i1 h (op x0 x0)) x0), (e87 x0 h)⟩) (i2 (i1 (d1 x0 x2) (op x0 x0)) x0) x2 (e87 x0 (d1 x0 x2))
  obtain ⟨d2, e108⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (i1 x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (i2 (i1 x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e109 : ∀ (x0 x1 : M), (i2 (i1 x0 (op x1 x1)) x1) = (d2 x0 x1) := fun x0 x1 => ((e108 x0 x1).symm : (i2 (i1 x0 (op x1 x1)) x1) = (d2 x0 x1))
  have e110 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e108 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i2 (i1 x1 (op x0 x0)) x0))).trans ((e87 x0 x1) : (d1 x0 (i2 (i1 x1 (op x0 x0)) x0)) = x1))
  have e111 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e108 (d1 x0 x1) x0) : (d2 (d1 x0 x1) x0) = (i2 (i1 (d1 x0 x1) (op x0 x0)) x0)).trans ((e107 x0 x1) : (i2 (i1 (d1 x0 x1) (op x0 x0)) x0) = x1))
  have e119 : ∀ (x0 x1 : M), (i3 (i1 x0 (op x1 x1)) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i1 x0 (op x1 x1)) h)) (e109 x0 x1).symm) : (i3 (i1 x0 (op x1 x1)) (d2 x0 x1)) = (i3 (i1 x0 (op x1 x1)) (i2 (i1 x0 (op x1 x1)) x1))).trans ((e40 (i1 x0 (op x1 x1)) x1) : (i3 (i1 x0 (op x1 x1)) (i2 (i1 x0 (op x1 x1)) x1)) = x1))
  have e135 : ∀ (x0 x1 : M), (i3 (i1 (d1 x0 x1) (op x0 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i1 (d1 x0 x1) (op x0 x0)) h)) (e111 x0 x1).symm) : (i3 (i1 (d1 x0 x1) (op x0 x0)) x1) = (i3 (i1 (d1 x0 x1) (op x0 x0)) (d2 (d1 x0 x1) x0))).trans ((e119 (d1 x0 x1) x0) : (i3 (i1 (d1 x0 x1) (op x0 x0)) (d2 (d1 x0 x1) x0)) = x0))
  have e137 : ∀ (x1 x2 : M), (i1 (d1 (i3 x2 x1) x1) (op (i3 x2 x1) (i3 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 h x1)) (fun (h : M) => ⟨(i1 (d1 h x1) (op h h)), (e135 h x1)⟩) (i1 (d1 (i3 x2 x1) x1) (op (i3 x2 x1) (i3 x2 x1))) x2 (e135 (i3 x2 x1) x1)
  obtain ⟨d3, e138⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i1 (d1 x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (i1 (d1 x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e140 : ∀ (x0 x1 : M), (i3 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1)) (e138 x0 x1)) : (i3 (d3 x0 x1) x1) = (i3 (i1 (d1 x0 x1) (op x0 x0)) x1)).trans ((e135 x0 x1) : (i3 (i1 (d1 x0 x1) (op x0 x0)) x1) = x0))
  have e141 : ∀ (x0 x1 : M), (d3 (i3 x0 x1) x1) = x0 := fun x0 x1 => (((e138 (i3 x0 x1) x1) : (d3 (i3 x0 x1) x1) = (i1 (d1 (i3 x0 x1) x1) (op (i3 x0 x1) (i3 x0 x1)))).trans ((e137 x1 x0) : (i1 (d1 (i3 x0 x1) x1) (op (i3 x0 x1) (i3 x0 x1))) = x0))
  have e145 : ∀ (x0 x1 : M), (i2 (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (d3 x0 x1) h)) (e140 x0 x1).symm) : (i2 (d3 x0 x1) x0) = (i2 (d3 x0 x1) (i3 (d3 x0 x1) x1))).trans ((e44 (d3 x0 x1) x1) : (i2 (d3 x0 x1) (i3 (d3 x0 x1) x1)) = x1))
  have e146 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d3 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e140 x1 x0).symm) : (op (op x0 x1) x1) = (op (op x0 x1) (i3 (d3 x1 x0) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) (i3 (d3 x1 x0) x0))) (e140 x1 x0).symm) : (op (op x0 x1) (i3 (d3 x1 x0) x0)) = (op (op x0 (i3 (d3 x1 x0) x0)) (i3 (d3 x1 x0) x0)))).trans ((e19 x0 (d3 x1 x0)) : (op (op x0 (i3 (d3 x1 x0) x0)) (i3 (d3 x1 x0) x0)) = (d3 x1 x0)))
  have e147 : ∀ (x0 x1 : M), (i1 (d3 x0 x1) (op x1 x0)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 (d3 x0 x1) (op x1 h))) (e140 x0 x1).symm) : (i1 (d3 x0 x1) (op x1 x0)) = (i1 (d3 x0 x1) (op x1 (i3 (d3 x0 x1) x1)))).trans ((e47 (d3 x0 x1) x1) : (i1 (d3 x0 x1) (op x1 (i3 (d3 x0 x1) x1))) = (i3 (d3 x0 x1) x1))).trans ((e140 x0 x1) : (i3 (d3 x0 x1) x1) = x0))
  have e152 : ∀ (x0 x1 : M), (i1 x0 (op x1 x1)) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e141 (i1 x0 (op x1 x1)) (d2 x0 x1)).symm : (i1 x0 (op x1 x1)) = (d3 (i3 (i1 x0 (op x1 x1)) (d2 x0 x1)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e119 x0 x1)) : (d3 (i3 (i1 x0 (op x1 x1)) (d2 x0 x1)) (d2 x0 x1)) = (d3 x1 (d2 x0 x1))))
  have e165 : ∀ (x0 x1 : M), (i1 (d3 (i1 x0 x1) x1) x0) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d3 (i1 x0 x1) x1) h)) (e15 x1 x0).symm) : (i1 (d3 (i1 x0 x1) x1) x0) = (i1 (d3 (i1 x0 x1) x1) (op x1 (i1 x0 x1)))).trans ((e147 (i1 x0 x1) x1) : (i1 (d3 (i1 x0 x1) x1) (op x1 (i1 x0 x1))) = (i1 x0 x1)))
  obtain ⟨d6, e385⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (i2 (d1 x1 (i2 x0 x1)) x0) := ⟨fun x0 x1 => (i2 (d1 x1 (i2 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e387 : ∀ (x0 x1 : M), (i1 (op x0 x0) (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 x0) h)) (e385 x1 x0)) : (i1 (op x0 x0) (d6 x1 x0)) = (i1 (op x0 x0) (i2 (d1 x0 (i2 x1 x0)) x1))).trans ((e93 x0 x1) : (i1 (op x0 x0) (i2 (d1 x0 (i2 x1 x0)) x1)) = x1))
  have e402 : ∀ (x0 x1 : M), (d3 x0 (d2 (d3 x1 (d6 x1 x0)) x0)) = x1 := fun x0 x1 => (((((e152 (d3 x1 (d6 x1 x0)) x0).symm : (d3 x0 (d2 (d3 x1 (d6 x1 x0)) x0)) = (i1 (d3 x1 (d6 x1 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (i1 (d3 h (d6 x1 x0)) (op x0 x0))) (e387 x0 x1).symm) : (i1 (d3 x1 (d6 x1 x0)) (op x0 x0)) = (i1 (d3 (i1 (op x0 x0) (d6 x1 x0)) (d6 x1 x0)) (op x0 x0)))).trans ((e165 (op x0 x0) (d6 x1 x0)) : (i1 (d3 (i1 (op x0 x0) (d6 x1 x0)) (d6 x1 x0)) (op x0 x0)) = (i1 (op x0 x0) (d6 x1 x0)))).trans ((e387 x0 x1) : (i1 (op x0 x0) (d6 x1 x0)) = x1))
  have e469 : ∀ (x0 x2 : M), (d2 (d3 (d3 x0 x2) (d6 (d3 x0 x2) x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 x0 h)) (fun (h : M) => ⟨(d2 (d3 h (d6 h x0)) x0), (e402 x0 h)⟩) (d2 (d3 (d3 x0 x2) (d6 (d3 x0 x2) x0)) x0) x2 (e402 x0 (d3 x0 x2))
  obtain ⟨d7, e470⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d2 (d3 x0 (d6 x0 x1)) x1) := ⟨fun x0 x1 => (d2 (d3 x0 (d6 x0 x1)) x1), fun x0 x1 => rfl⟩
  have e472 : ∀ (x0 x1 : M), (d3 x0 (d7 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 x0 h)) (e470 x1 x0)) : (d3 x0 (d7 x1 x0)) = (d3 x0 (d2 (d3 x1 (d6 x1 x0)) x0))).trans ((e402 x0 x1) : (d3 x0 (d2 (d3 x1 (d6 x1 x0)) x0)) = x1))
  have e473 : ∀ (x0 x1 : M), (d7 (d3 x0 x1) x0) = x1 := fun x0 x1 => (((e470 (d3 x0 x1) x0) : (d7 (d3 x0 x1) x0) = (d2 (d3 (d3 x0 x1) (d6 (d3 x0 x1) x0)) x0)).trans ((e469 x0 x1) : (d2 (d3 (d3 x0 x1) (d6 (d3 x0 x1) x0)) x0) = x1))
  have e481 : ∀ (x0 x1 : M), (i2 x0 x1) = (d7 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e472 x1 x0).symm) : (i2 x0 x1) = (i2 (d3 x1 (d7 x0 x1)) x1)).trans ((e145 x1 (d7 x0 x1)) : (i2 (d3 x1 (d7 x0 x1)) x1) = (d7 x0 x1)))
  have e25013 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op (op (d1 x0 h) (op x0 x2)) x0)) (e473 x0 x1).symm) : (op (op (d1 x0 x1) (op x0 x2)) x0) = (op (op (d1 x0 (d7 (d3 x0 x1) x0)) (op x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op (d1 x0 h) (op x0 x2)) x0)) (e481 (d3 x0 x1) x0).symm) : (op (op (d1 x0 (d7 (d3 x0 x1) x0)) (op x0 x2)) x0) = (op (op (d1 x0 (i2 (d3 x0 x1) x0)) (op x0 x2)) x0))).trans ((congrArg (fun (h : M) => (op (op h (op x0 x2)) x0)) (e81 x0 (d3 x0 x1)).symm) : (op (op (d1 x0 (i2 (d3 x0 x1) x0)) (op x0 x2)) x0) = (op (op (op (op x0 x0) (d3 x0 x1)) (op x0 x2)) x0))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x0) h) (op x0 x2)) x0)) (e146 x1 x0).symm) : (op (op (op (op x0 x0) (d3 x0 x1)) (op x0 x2)) x0) = (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0))).trans ((e14 x0 x1 x2) : (op (op (op (op x0 x0) (op (op x1 x0) x0)) (op x0 x2)) x0) = x2))
  have e25020 : ∀ (x0 x1 : M), (d3 x0 (d1 x0 x1)) = (i3 x0 x0) := fun x0 x1 => ((((e146 (d1 x0 x1) x0).symm : (d3 x0 (d1 x0 x1)) = (op (op (d1 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (d1 x0 x1) h) x0)) (e58 x0).symm) : (op (op (d1 x0 x1) x0) x0) = (op (op (d1 x0 x1) (op x0 (i3 x0 x0))) x0))).trans ((e25013 x0 x1 (i3 x0 x0)) : (op (op (d1 x0 x1) (op x0 (i3 x0 x0))) x0) = (i3 x0 x0)))
  have e25217 : ∀ (x0 x1 : M), (d3 x0 x1) = (i3 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 x0 h)) (e110 x0 x1).symm) : (d3 x0 x1) = (d3 x0 (d1 x0 (d2 x1 x0)))).trans ((e25020 x0 (d2 x1 x0)) : (d3 x0 (d1 x0 (d2 x1 x0))) = (i3 x0 x0)))
  have e25251 : ∀ (x0 x1 : M), (i3 x0 x0) = x1 := fun x0 x1 => (((e25217 x0 (d7 x1 x0)).symm : (i3 x0 x0) = (d3 x0 (d7 x1 x0))).trans ((e472 x0 x1) : (d3 x0 (d7 x1 x0)) = x1))
  intro ua ub
  exact (e25251 ua ua).symm.trans (e25251 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op (op x2 x1) x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

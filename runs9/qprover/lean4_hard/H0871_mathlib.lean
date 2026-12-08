import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x2 x3) x3)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x2 x3) x3)) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x2) x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op (op x1 x2) x2)) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op (op c900 c900) c900)) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op (op c900 c900) c900)) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op (op c900 c900) c900)) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 (op (op c900 c900) c900)) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op (op c900 c900) c900)) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c910) = (op (op c901 c910) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x2) x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op (op x1 x2) x2)) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (i1 x1 x2))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op h (i1 x1 x2))) (op x0 x3)) x0) (op x0 x0))) (s4_6 x2 x1).symm) : (op (op (op (op x0 (op x1 (i1 x1 x2))) (op x0 x3)) x0) (op x0 x0)) = (op (op (op (op x0 (op (op x2 (i1 x1 x2)) (i1 x1 x2))) (op x0 x3)) x0) (op x0 x0))).trans ((s4_5 x0 x2 (i1 x1 x2) x3) : (op (op (op (op x0 (op (op x2 (i1 x1 x2)) (i1 x1 x2))) (op x0 x3)) x0) (op x0 x0)) = x3))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) x0) (op x0 x0))) (s4_6 x1 x1).symm) : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (op x1 (i1 x1 x1))) (op x0 x2)) x0) (op x0 x0))).trans ((s4_10 x0 x1 x1 x2) : (op (op (op (op x0 (op x1 (i1 x1 x1))) (op x0 x2)) x0) (op x0 x0)) = x2))
    have s4_19 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s4_15 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_27 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_19 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_19 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_33 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_27 (op x0 (op x0 x1)) x0).symm : x0 = (op (op (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((s4_19 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_33 c900 c900).symm : c900 = c900).trans ((s4_33 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x1) x1) x0 (e4 x1 (op (op x0 x1) x1))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x2) x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op (op x1 x2) x2)) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_10 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) x1) = x0)
    have s6_11 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x1) x1) = x0)
    have s6_12 : (op (op c900 c900) c910) = (op (op c901 c901) c910) := (hyp : (op (op c900 c900) c910) = (op (op c901 c901) c910))
    have s6_15 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = (i2 (op x0 x1) x1) := fun x0 x1 => (((s6_11 (op (i2 x0 x1) x1) x1).symm : (op (i2 x0 x1) x1) = (i2 (op (op (op (i2 x0 x1) x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i2 (op h x1) x1)) (s6_10 x0 x1)) : (i2 (op (op (op (i2 x0 x1) x1) x1) x1) x1) = (i2 (op x0 x1) x1)))
    have s6_17 : (op c900 c900) = (op c901 c901) := ((((s6_11 (op c900 c900) c910).symm : (op c900 c900) = (i2 (op (op (op c900 c900) c910) c910) c910)).trans ((congrArg (fun (h : M) => (i2 (op h c910) c910)) s6_12) : (i2 (op (op (op c900 c900) c910) c910) c910) = (i2 (op (op (op c901 c901) c910) c910) c910))).trans ((s6_11 (op c901 c901) c910) : (i2 (op (op (op c901 c901) c910) c910) c910) = (op c901 c901)))
    have s6_47 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) x0) (op x0 x0))) (s6_11 x1 x0).symm) : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (i2 (op (op x1 x0) x0) x0)) (op x0 x2)) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) x0) (op x0 x0))) (s6_15 (op x1 x0) x0).symm) : (op (op (op (op x0 (i2 (op (op x1 x0) x0) x0)) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (op (i2 (op x1 x0) x0) x0)) (op x0 x2)) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 (op h x0)) (op x0 x2)) x0) (op x0 x0))) (s6_15 x1 x0).symm) : (op (op (op (op x0 (op (i2 (op x1 x0) x0) x0)) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (op (op (i2 x1 x0) x0) x0)) (op x0 x2)) x0) (op x0 x0)))).trans ((s6_7 x0 (i2 x1 x0) x0 x2) : (op (op (op (op x0 (op (op (i2 x1 x0) x0) x0)) (op x0 x2)) x0) (op x0 x0)) = x2))
    have s6_55 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s6_8 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s6_47 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s6_81 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s6_55 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s6_55 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s6_86 : c900 = c901 := (((((s6_81 c900 c900).symm : c900 = (op (op c900 c900) (op c900 c900))).trans ((congrArg (fun (h : M) => (op h (op c900 c900))) s6_17) : (op (op c900 c900) (op c900 c900)) = (op (op c901 c901) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c901 c901) h)) s6_17) : (op (op c901 c901) (op c900 c900)) = (op (op c901 c901) (op c901 c901)))).trans ((s6_81 c901 c901) : (op (op c901 c901) (op c901 c901)) = c901))
    exact (s6_86 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x0 x0) x1) x1) x0 (e6 x1 (op (op x0 x0) x1))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x2) x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op (op x1 x2) x2)) (op x0 x3)) x0) (op x0 x0)) = x3)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e11 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x1) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op x0 x0) x1) x1) = x0)
  have e17 : ∀ (x1 x2 : M), (op (i2 (op x2 x1) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (i2 h x1) x1), (e11 h x1)⟩) (op (i2 (op x2 x1) x1) x1) x2 (e11 (op x2 x1) x1)
  have e18 : ∀ (x0 x1 : M), (op (i2 (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e17 x1 x0) : (op (i2 (op x0 x1) x1) x1) = x0)
  have e24 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = (i2 (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i2 h x1) x1)) (e18 x0 x1).symm) : (op (i2 x0 x1) x1) = (op (i2 (op (i2 (op x0 x1) x1) x1) x1) x1)).trans ((e18 (i2 (op x0 x1) x1) x1) : (op (i2 (op (i2 (op x0 x1) x1) x1) x1) x1) = (i2 (op x0 x1) x1)))
  have e27 : ∀ (x1 x2 : M), (op (i3 (op x2 x1) x1) (i3 (op x2 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 (op h x1) x1)) (fun (h : M) => ⟨(op h h), (e14 h x1)⟩) (op (i3 (op x2 x1) x1) (i3 (op x2 x1) x1)) x2 (e14 (i3 (op x2 x1) x1) x1)
  have e28 : ∀ (x0 x1 : M), (op (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)) = x0 := fun x0 x1 => ((e27 x1 x0) : (op (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)) = x0)
  have e40 : ∀ (x0 x1 x2 : M), (i3 (op x0 x1) x1) = (i3 (op x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h x1) x1)) (e28 x0 x2).symm) : (i3 (op x0 x1) x1) = (i3 (op (op (i3 (op x0 x2) x2) (i3 (op x0 x2) x2)) x1) x1)).trans ((e14 (i3 (op x0 x2) x2) x1) : (i3 (op (op (i3 (op x0 x2) x2) (i3 (op x0 x2) x2)) x1) x1) = (i3 (op x0 x2) x2)))
  have e58 : ∀ (x0 x1 x2 : M), (op (i3 (op x0 x1) x1) (i3 (op x0 x2) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i3 (op x0 x2) x2))) (e40 x0 x2 x1).symm) : (op (i3 (op x0 x1) x1) (i3 (op x0 x2) x2)) = (op (i3 (op x0 x2) x2) (i3 (op x0 x2) x2))).trans ((e28 x0 x2) : (op (i3 (op x0 x2) x2) (i3 (op x0 x2) x2)) = x0))
  have e1391 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x4 (op x0 x0)))) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op (op x1 x2) x2)) (op x0 h)) x0), (e8 x0 x1 x2 h)⟩) (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x4 (op x0 x0)))) x0) x4 (e8 x0 x1 x2 (op x4 (op x0 x0)))
  obtain ⟨d1, e1392⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op (op x0 x0) x0)) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op (op x0 x0) x0)) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e1394 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e1392 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op (op x0 x0) x0)) (op x1 x0)) x1) (op x1 x1))).trans ((e8 x1 x0 x0 x0) : (op (op (op (op x1 (op (op x0 x0) x0)) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e1395 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e1392 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e1391 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e1396 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x3 (op x0 x0)))) x0) = x3 := fun x0 x1 x2 x3 => ((e1391 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x3 (op x0 x0)))) x0) = x3)
  obtain ⟨d2, e1398⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op (op x0 x0) x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e1400 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e1398 x0 x1)) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (op (op (op (op x1 (op (op x0 x0) x0)) (op x1 x0)) x1) (op x1 x1))).trans ((e8 x1 x0 x0 x0) : (op (op (op (op x1 (op (op x0 x0) x0)) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e1453 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e10 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e1394 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e1462 : ∀ (x0 x1 x2 : M), (op (d1 x0 (i3 (op x1 x2) x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 (i3 (op x1 x2) x2)) h)) (e58 x1 x2 x2).symm) : (op (d1 x0 (i3 (op x1 x2) x2)) x1) = (op (d1 x0 (i3 (op x1 x2) x2)) (op (i3 (op x1 x2) x2) (i3 (op x1 x2) x2)))).trans ((e1394 x0 (i3 (op x1 x2) x2)) : (op (d1 x0 (i3 (op x1 x2) x2)) (op (i3 (op x1 x2) x2) (i3 (op x1 x2) x2))) = x0))
  have e1503 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) (i3 (op x1 x2) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) (i3 (op x1 x2) x2))) (e58 x1 x2 x2).symm) : (d1 (op x0 x1) (i3 (op x1 x2) x2)) = (d1 (op x0 (op (i3 (op x1 x2) x2) (i3 (op x1 x2) x2))) (i3 (op x1 x2) x2))).trans ((e1395 x0 (i3 (op x1 x2) x2)) : (d1 (op x0 (op (i3 (op x1 x2) x2) (i3 (op x1 x2) x2))) (i3 (op x1 x2) x2)) = x0))
  have e1506 : ∀ (x1 x2 : M), (op (d2 (op x2 (op x1 x1)) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e1400 h x1)⟩) (op (d2 (op x2 (op x1 x1)) x1) x1) x2 (e1400 (op x2 (op x1 x1)) x1)
  have e1507 : ∀ (x0 x1 : M), (op (d2 (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => ((e1506 x1 x0) : (op (d2 (op x0 (op x1 x1)) x1) x1) = x0)
  have e1554 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e1395 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e1400 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) (op x1 x1)) x1) = (d1 x0 x1)))
  obtain ⟨d3, e1556⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e1557 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e1556 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e1634 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e1557 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e1395 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e1638 : ∀ (x0 x1 : M), (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (op x0 (op x1 x1)) x1))) (e1507 x0 x1).symm) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1))).trans ((e10 (d2 (op x0 (op x1 x1)) x1) x1) : (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e1750 : ∀ (x0 x1 x2 : M), (i3 (op (i1 x0 (d1 x0 x1)) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h x2) x2)) (e1453 x1 x0).symm) : (i3 (op (i1 x0 (d1 x0 x1)) x2) x2) = (i3 (op (op x1 x1) x2) x2)).trans ((e14 x1 x2) : (i3 (op (op x1 x1) x2) x2) = x1))
  have e1841 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x1))) (e1554 x0 x1).symm) : (i1 (d1 x0 x1) (d2 x0 x1)) = (i1 (op (d2 x0 x1) x1) (d2 x0 x1))).trans ((e10 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) (d2 x0 x1)) = x1))
  have e1902 : ∀ (x1 x2 x3 : M), (d1 (op x3 x1) (i3 (op x1 x2) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(d1 h (i3 (op x1 x2) x2)), (e1462 h x1 x2)⟩) (d1 (op x3 x1) (i3 (op x1 x2) x2)) x3 (e1462 (op x3 x1) x1 x2)
  obtain ⟨d4, e1903⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (i3 (op x1 x0) x0)) := ⟨fun x0 x1 => (d1 x0 (i3 (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e1905 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e1903 x0 x1)) : (op (d4 x0 x1) x1) = (op (d1 x0 (i3 (op x1 x0) x0)) x1)).trans ((e1462 x0 x1 x0) : (op (d1 x0 (i3 (op x1 x0) x0)) x1) = x0))
  have e1906 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e1903 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (d1 (op x0 x1) (i3 (op x1 (op x0 x1)) (op x0 x1)))).trans ((e1902 x1 (op x0 x1) x0) : (d1 (op x0 x1) (i3 (op x1 (op x0 x1)) (op x0 x1))) = x0))
  have e1976 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) x1)) (e1905 x0 x1).symm) : (i2 (op x0 x1) x1) = (i2 (op (op (d4 x0 x1) x1) x1) x1)).trans ((e12 (d4 x0 x1) x1) : (i2 (op (op (d4 x0 x1) x1) x1) x1) = (d4 x0 x1)))
  have e2022 : ∀ (x0 x1 : M), (d4 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (i1 x0 x1))) (e9 x1 x0).symm) : (d4 x0 (i1 x0 x1)) = (d4 (op x1 (i1 x0 x1)) (i1 x0 x1))).trans ((e1906 x1 (i1 x0 x1)) : (d4 (op x1 (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e2284 : ∀ (x0 x2 : M), (d2 (op x0 (op (i1 x0 x2) (i1 x0 x2))) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (op x0 (op h h)) h), (e1638 x0 h)⟩) (d2 (op x0 (op (i1 x0 x2) (i1 x0 x2))) (i1 x0 x2)) x2 (e1638 x0 (i1 x0 x2))
  obtain ⟨d5, e2285⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (d2 (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e2287 : ∀ (x0 x1 : M), (i1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e2285 x1 x0)) : (i1 x0 (d5 x1 x0)) = (i1 x0 (d2 (op x0 (op x1 x1)) x1))).trans ((e1638 x0 x1) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e2288 : ∀ (x0 x1 : M), (d5 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e2285 (i1 x0 x1) x0) : (d5 (i1 x0 x1) x0) = (d2 (op x0 (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1))).trans ((e2284 x0 x1) : (d2 (op x0 (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1)) = x1))
  have e2300 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e2287 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (i1 x1 (d5 x0 x1)))).trans ((e9 (d5 x0 x1) x1) : (op (d5 x0 x1) (i1 x1 (d5 x0 x1))) = x1))
  have e2329 : ∀ (x0 x1 : M), (d4 x0 x1) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e2287 x0 x1).symm) : (d4 x0 x1) = (d4 x0 (i1 x0 (d5 x1 x0)))).trans ((e2022 x0 (d5 x1 x0)) : (d4 x0 (i1 x0 (d5 x1 x0))) = (d5 x1 x0)))
  have e2333 : ∀ (x0 x1 : M), (d5 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x1 x0))) (e10 x1 x0).symm) : (d5 x0 (op x1 x0)) = (d5 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e2288 (op x1 x0) x1) : (d5 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e2404 : ∀ (x0 x2 x3 : M), (op (i1 x0 (d1 x0 (i3 x3 x2))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i3 h x2)) (fun (h : M) => ⟨(op (i1 x0 (d1 x0 h)) x2), (e1750 x0 h x2)⟩) (op (i1 x0 (d1 x0 (i3 x3 x2))) x2) x3 (e1750 x0 (i3 x3 x2) x2)
  obtain ⟨d6, e2405⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (i1 x0 (d1 x0 x0)) x1) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x0)) x1), fun x0 x1 => rfl⟩
  have e2408 : ∀ (x0 x1 : M), (d6 (i3 x0 x1) x1) = x0 := fun x0 x1 => (((e2405 (i3 x0 x1) x1) : (d6 (i3 x0 x1) x1) = (op (i1 (i3 x0 x1) (d1 (i3 x0 x1) (i3 x0 x1))) x1)).trans ((e2404 (i3 x0 x1) x1 x0) : (op (i1 (i3 x0 x1) (d1 (i3 x0 x1) (i3 x0 x1))) x1) = x0))
  have e2410 : ∀ (x0 x2 x3 : M), (i1 x0 (d1 x0 (i3 (op x3 x2) x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i3 (op h x2) x2)) (fun (h : M) => ⟨(i1 x0 (d1 x0 h)), (e1750 x0 h x2)⟩) (i1 x0 (d1 x0 (i3 (op x3 x2) x2))) x3 (e1750 x0 (i3 (op x3 x2) x2) x2)
  obtain ⟨d7, e2411⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (i1 x0 (d1 x0 x0)) := ⟨fun x0 => (i1 x0 (d1 x0 x0)), fun x0 => rfl⟩
  have e2412 : ∀ (x0 : M), (op x0 x0) = (d7 x0) := fun x0 => (((e1453 x0 x0) : (op x0 x0) = (i1 x0 (d1 x0 x0))).trans ((e2411 x0).symm : (i1 x0 (d1 x0 x0)) = (d7 x0)))
  have e2413 : ∀ (x0 x1 : M), (i3 (op (d7 x0) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) x1)) (e2411 x0)) : (i3 (op (d7 x0) x1) x1) = (i3 (op (i1 x0 (d1 x0 x0)) x1) x1)).trans ((e1750 x0 x0 x1) : (i3 (op (i1 x0 (d1 x0 x0)) x1) x1) = x0))
  have e2414 : ∀ (x0 x1 : M), (d7 (i3 (op x0 x1) x1)) = x0 := fun x0 x1 => (((e2411 (i3 (op x0 x1) x1)) : (d7 (i3 (op x0 x1) x1)) = (i1 (i3 (op x0 x1) x1) (d1 (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)))).trans ((e2410 (i3 (op x0 x1) x1) x1 x0) : (i1 (i3 (op x0 x1) x1) (d1 (i3 (op x0 x1) x1) (i3 (op x0 x1) x1))) = x0))
  have e2510 : ∀ (x0 : M), (i1 (d7 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e2412 x0).symm) : (i1 (d7 x0) x0) = (i1 (op x0 x0) x0)).trans ((e10 x0 x0) : (i1 (op x0 x0) x0) = x0))
  have e2580 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d7 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 h) (d7 x1))) (e2413 x1 x0).symm) : (op (d1 x0 x1) (d7 x1)) = (op (d1 x0 (i3 (op (d7 x1) x0) x0)) (d7 x1))).trans ((e1462 x0 (d7 x1) x0) : (op (d1 x0 (i3 (op (d7 x1) x0) x0)) (d7 x1)) = x0))
  have e2582 : ∀ (x0 x1 : M), (d1 (op x0 (d7 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 (d7 x1)) h)) (e2413 x1 x0).symm) : (d1 (op x0 (d7 x1)) x1) = (d1 (op x0 (d7 x1)) (i3 (op (d7 x1) x0) x0))).trans ((e1503 x0 (d7 x1) x0) : (d1 (op x0 (d7 x1)) (i3 (op (d7 x1) x0) x0)) = x0))
  have e2583 : ∀ (x0 x1 : M), (op (d7 x0) x1) = (d6 x0 x1) := fun x0 x1 => (((e2408 (op (d7 x0) x1) x1).symm : (op (d7 x0) x1) = (d6 (i3 (op (d7 x0) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e2413 x0 x1)) : (d6 (i3 (op (d7 x0) x1) x1) x1) = (d6 x0 x1)))
  have e2610 : ∀ (x0 x1 : M), (d7 (i3 x0 x1)) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d7 (i3 h x1))) (e2300 x1 x0).symm) : (d7 (i3 x0 x1)) = (d7 (i3 (op (d5 x1 x0) x1) x1))).trans ((e2414 (d5 x1 x0) x1) : (d7 (i3 (op (d5 x1 x0) x1) x1)) = (d5 x1 x0)))
  have e2917 : ∀ (x0 x1 : M), (op (op x0 x1) (d7 x1)) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d7 x1))) (e1634 x0 x1).symm) : (op (op x0 x1) (d7 x1)) = (op (d1 (d3 x0 x1) x1) (d7 x1))).trans ((e2580 (d3 x0 x1) x1) : (op (d1 (d3 x0 x1) x1) (d7 x1)) = (d3 x0 x1)))
  have e2940 : ∀ (x0 x1 : M), (d1 (d6 x0 (d7 x1)) x1) = (d7 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e2583 x0 (d7 x1)).symm) : (d1 (d6 x0 (d7 x1)) x1) = (d1 (op (d7 x0) (d7 x1)) x1)).trans ((e2582 (d7 x0) x1) : (d1 (op (d7 x0) (d7 x1)) x1) = (d7 x0)))
  have e2955 : ∀ (x0 x1 x2 : M), (op (d5 x0 x1) x2) = (d6 (i3 x1 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e2610 x1 x0).symm) : (op (d5 x0 x1) x2) = (op (d7 (i3 x1 x0)) x2)).trans ((e2583 (i3 x1 x0) x2) : (op (d7 (i3 x1 x0)) x2) = (d6 (i3 x1 x0) x2)))
  have e3000 : ∀ (x0 x1 : M), (i1 (d7 x0) (d2 (d6 x0 (d7 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (d6 x0 (d7 x1)) x1))) (e2940 x0 x1).symm) : (i1 (d7 x0) (d2 (d6 x0 (d7 x1)) x1)) = (i1 (d1 (d6 x0 (d7 x1)) x1) (d2 (d6 x0 (d7 x1)) x1))).trans ((e1841 (d6 x0 (d7 x1)) x1) : (i1 (d1 (d6 x0 (d7 x1)) x1) (d2 (d6 x0 (d7 x1)) x1)) = x1))
  have e3172 : ∀ (x0 x2 : M), (d2 (d6 x0 (d7 (i1 (d7 x0) x2))) (i1 (d7 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 (d7 x0) h)) (fun (h : M) => ⟨(d2 (d6 x0 (d7 h)) h), (e3000 x0 h)⟩) (d2 (d6 x0 (d7 (i1 (d7 x0) x2))) (i1 (d7 x0) x2)) x2 (e3000 x0 (i1 (d7 x0) x2))
  obtain ⟨d9, e3173⟩ : ∃ d9 : M → M → M, ∀ (x0 x1 : M), (d9 x0 x1) = (d2 (d6 x1 (d7 x0)) x0) := ⟨fun x0 x1 => (d2 (d6 x1 (d7 x0)) x0), fun x0 x1 => rfl⟩
  have e3175 : ∀ (x0 x1 : M), (i1 (d7 x0) (d9 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d7 x0) h)) (e3173 x1 x0)) : (i1 (d7 x0) (d9 x1 x0)) = (i1 (d7 x0) (d2 (d6 x0 (d7 x1)) x1))).trans ((e3000 x0 x1) : (i1 (d7 x0) (d2 (d6 x0 (d7 x1)) x1)) = x1))
  have e3176 : ∀ (x0 x1 : M), (d9 (i1 (d7 x0) x1) x0) = x1 := fun x0 x1 => (((e3173 (i1 (d7 x0) x1) x0) : (d9 (i1 (d7 x0) x1) x0) = (d2 (d6 x0 (d7 (i1 (d7 x0) x1))) (i1 (d7 x0) x1))).trans ((e3172 x0 x1) : (d2 (d6 x0 (d7 (i1 (d7 x0) x1))) (i1 (d7 x0) x1)) = x1))
  have e3186 : ∀ (x0 x1 : M), (d5 x0 (d7 x1)) = (d9 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (d7 x1))) (e3175 x1 x0).symm) : (d5 x0 (d7 x1)) = (d5 (i1 (d7 x1) (d9 x0 x1)) (d7 x1))).trans ((e2288 (d7 x1) (d9 x0 x1)) : (d5 (i1 (d7 x1) (d9 x0 x1)) (d7 x1)) = (d9 x0 x1)))
  have e3194 : ∀ (x0 : M), (d9 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d9 h x0)) (e2510 x0).symm) : (d9 x0 x0) = (d9 (i1 (d7 x0) x0) x0)).trans ((e3176 x0 x0) : (d9 (i1 (d7 x0) x0) x0) = x0))
  have e3954 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x3 (d7 x0)))) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x3 h))) x0)) (e2412 x0).symm) : (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x3 (d7 x0)))) x0) = (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x3 (op x0 x0)))) x0)).trans ((e1396 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 x2) x2)) (op x0 (op x3 (op x0 x0)))) x0) = x3))
  have e3955 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op (op x1 x2) x2)) (op x0 (op (op x4 x0) (d7 x0)))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op x1 x2) x2)) (op x0 (op h (d7 x0)))), (e3954 x0 x1 x2 h)⟩) (op (op x0 (op (op x1 x2) x2)) (op x0 (op (op x4 x0) (d7 x0)))) x4 (e3954 x0 x1 x2 (op x4 x0))
  have e3956 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x2)) (op x0 (d3 x3 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op (op x1 x2) x2)) (op x0 h))) (e2917 x3 x0).symm) : (op (op x0 (op (op x1 x2) x2)) (op x0 (d3 x3 x0))) = (op (op x0 (op (op x1 x2) x2)) (op x0 (op (op x3 x0) (d7 x0))))).trans ((e3955 x0 x1 x2 x3) : (op (op x0 (op (op x1 x2) x2)) (op x0 (op (op x3 x0) (d7 x0)))) = x3))
  have e4020 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d3 x2 x0))) = x2 := fun x0 x1 x2 => (((((((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d3 x2 x0)))) (e2408 x1 x0).symm) : (op (op x0 x1) (op x0 (d3 x2 x0))) = (op (op x0 (d6 (i3 x1 x0) x0)) (op x0 (d3 x2 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d3 x2 x0)))) (e2955 x0 x1 x0).symm) : (op (op x0 (d6 (i3 x1 x0) x0)) (op x0 (d3 x2 x0))) = (op (op x0 (op (d5 x0 x1) x0)) (op x0 (d3 x2 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op h x0)) (op x0 (d3 x2 x0)))) (e2329 x1 x0).symm) : (op (op x0 (op (d5 x0 x1) x0)) (op x0 (d3 x2 x0))) = (op (op x0 (op (d4 x1 x0) x0)) (op x0 (d3 x2 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op h x0)) (op x0 (d3 x2 x0)))) (e1976 x1 x0).symm) : (op (op x0 (op (d4 x1 x0) x0)) (op x0 (d3 x2 x0))) = (op (op x0 (op (i2 (op x1 x0) x0) x0)) (op x0 (d3 x2 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op h x0)) (op x0 (d3 x2 x0)))) (e24 x1 x0).symm) : (op (op x0 (op (i2 (op x1 x0) x0) x0)) (op x0 (d3 x2 x0))) = (op (op x0 (op (op (i2 x1 x0) x0) x0)) (op x0 (d3 x2 x0))))).trans ((e3956 x0 (i2 x1 x0) x0 x2) : (op (op x0 (op (op (i2 x1 x0) x0) x0)) (op x0 (d3 x2 x0))) = x2))
  have e4347 : ∀ (x0 x1 : M), (d7 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((e2412 (op x0 (d3 x1 x0))).symm : (d7 (op x0 (d3 x1 x0))) = (op (op x0 (d3 x1 x0)) (op x0 (d3 x1 x0)))).trans ((e4020 x0 (d3 x1 x0) x1) : (op (op x0 (d3 x1 x0)) (op x0 (d3 x1 x0))) = x1))
  have e4382 : ∀ (x0 x2 : M), (op x0 (d3 (d7 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d7 h)) (fun (h : M) => ⟨(op x0 (d3 h x0)), (e4347 x0 h)⟩) (op x0 (d3 (d7 x2) x0)) x2 (e4347 x0 (d7 x2))
  have e4383 : ∀ (x0 x1 : M), (op x0 (d3 (d7 x1) x0)) = x1 := fun x0 x1 => ((e4382 x0 x1) : (op x0 (d3 (d7 x1) x0)) = x1)
  have e4481 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d7 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e4383 x0 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op x0 (d3 (d7 x2) x0)))).trans ((e4020 x0 x1 (d7 x2)) : (op (op x0 x1) (op x0 (d3 (d7 x2) x0))) = (d7 x2)))
  have e4668 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((((e2333 x2 (op x0 x1)).symm : (op x0 x1) = (d5 x2 (op (op x0 x1) x2))).trans ((congrArg (fun (h : M) => (d5 x2 h)) (e4481 x0 x1 x2)) : (d5 x2 (op (op x0 x1) x2)) = (d5 x2 (d7 x2)))).trans ((e3186 x2 x2) : (d5 x2 (d7 x2)) = (d9 x2 x2))).trans ((e3194 x2) : (d9 x2 x2) = x2))
  intro ua ub
  exact (e4668 ua ua ua).symm.trans (e4668 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x2 x3) x3)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

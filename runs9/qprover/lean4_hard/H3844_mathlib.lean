import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c910) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) c910) h) c910) (op c910 c910))) s2_4) : (op (op (op (op (op c910 c900) c910) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op (op c910 c900) c910) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 c900) c910) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 x2)) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) x1) (op x1 x1))).trans ((s4_5 x1 (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_20 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_10 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_10 (op (op x0 x1) (op x1 x0)) x1 x1) : (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_33 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_20 (op (op x0 x0) (op x0 x1)) x0).symm : x0 = (op (op (op (op x0 x0) (op x0 x1)) x0) (op x0 x0))).trans ((s4_10 x0 x0 x1) : (op (op (op (op x0 x0) (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_33 c900 c900).symm : c900 = c900).trans ((s4_33 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_11 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
    have s6_20 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 x2)) x1) (op x1 x1))) (s6_8 x1 x0).symm) : (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) x1) (op x1 x1))).trans ((s6_7 x1 (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s6_37 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s6_20 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s6_20 (op (op x0 x1) (op x1 x0)) x1 x1) : (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s6_41 : ∀ (x0 : M), (op x0 x0) = (i2 x0 x0) := fun x0 => (((s6_11 (op x0 x0) x0).symm : (op x0 x0) = (i2 (op (op (op x0 x0) x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (s6_37 (op x0 x0) x0)) : (i2 (op (op (op x0 x0) x0) (op x0 x0)) x0) = (i2 x0 x0)))
    have s6_49 : ∀ (x0 x1 : M), (op (op x0 x1) (i2 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (s6_41 x1).symm) : (op (op x0 x1) (i2 x1 x1)) = (op (op x0 x1) (op x1 x1))).trans ((s6_37 x0 x1) : (op (op x0 x1) (op x1 x1)) = x1))
    have s6_97 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((s6_49 (op (op x0 x0) (op x0 x1)) x0).symm : x0 = (op (op (op (op x0 x0) (op x0 x1)) x0) (i2 x0 x0))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x0) (op x0 x1)) x0) h)) (s6_41 x0).symm) : (op (op (op (op x0 x0) (op x0 x1)) x0) (i2 x0 x0)) = (op (op (op (op x0 x0) (op x0 x1)) x0) (op x0 x0)))).trans ((s6_20 x0 x0 x1) : (op (op (op (op x0 x0) (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s6_97 c900 c900).symm : c900 = c900).trans ((s6_97 c900 c901) : c900 = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x0 x2)) x0) (op x0 x0)) = x2)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e11 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) x0) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) x0) = x1)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) (i1 x0 x1))) (e9 x1 x0).symm) : (i2 (op x0 x1) (i1 x0 x1)) = (i2 (op (op x1 (i1 x0 x1)) x1) (i1 x0 x1))).trans ((e12 x1 (i1 x0 x1)) : (i2 (op (op x1 (i1 x0 x1)) x1) (i1 x0 x1)) = x1))
  have e22 : ∀ (x0 x1 : M), (i1 x0 (op x1 (i3 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x1 (i3 x0 x1)))) (e13 x1 x0).symm) : (i1 x0 (op x1 (i3 x0 x1))) = (i1 (op (op x1 (i3 x0 x1)) x1) (op x1 (i3 x0 x1)))).trans ((e10 (op x1 (i3 x0 x1)) x1) : (i1 (op (op x1 (i3 x0 x1)) x1) (op x1 (i3 x0 x1))) = x1))
  have e23 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i3 x0 x1))) (e13 x1 x0).symm) : (i2 x0 (i3 x0 x1)) = (i2 (op (op x1 (i3 x0 x1)) x1) (i3 x0 x1))).trans ((e12 x1 (i3 x0 x1)) : (i2 (op (op x1 (i3 x0 x1)) x1) (i3 x0 x1)) = x1))
  have e30 : ∀ (x0 x2 : M), (i3 x0 (i2 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(i3 x0 h), (e23 x0 h)⟩) (i3 x0 (i2 x0 x2)) x2 (e23 x0 (i2 x0 x2))
  have e31 : ∀ (x0 x1 : M), (i3 x0 (i2 x0 x1)) = x1 := fun x0 x1 => ((e30 x0 x1) : (i3 x0 (i2 x0 x1)) = x1)
  have e34 : ∀ (x0 x1 : M), (i2 x0 (i1 x1 (i1 x0 x1))) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 x1 (i1 x0 x1)))) (e9 x1 x0).symm) : (i2 x0 (i1 x1 (i1 x0 x1))) = (i2 (op x1 (i1 x0 x1)) (i1 x1 (i1 x0 x1)))).trans ((e18 x1 (i1 x0 x1)) : (i2 (op x1 (i1 x0 x1)) (i1 x1 (i1 x0 x1))) = (i1 x0 x1)))
  have e37 : ∀ (x0 x1 : M), (i1 x0 (op (i2 x0 x1) x1)) = (i2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 (op (i2 x0 x1) h))) (e31 x0 x1).symm) : (i1 x0 (op (i2 x0 x1) x1)) = (i1 x0 (op (i2 x0 x1) (i3 x0 (i2 x0 x1))))).trans ((e22 x0 (i2 x0 x1)) : (i1 x0 (op (i2 x0 x1) (i3 x0 (i2 x0 x1)))) = (i2 x0 x1)))
  have e46 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) x0) (op x0 (op x3 (op x0 x0)))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) (op x0 h)) x0), (e8 x0 x1 h)⟩) (op (op (op (op x0 x1) x0) (op x0 (op x3 (op x0 x0)))) x0) x3 (e8 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e47⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) x1) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e47 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op (op x1 x0) x1) (op x1 x0)) x1) (op x1 x1))).trans ((e8 x1 x0 x0) : (op (op (op (op (op x1 x0) x1) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e50 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e47 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op (op x1 (op x0 (op x1 x1))) x1) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e46 x1 (op x0 (op x1 x1)) x0) : (op (op (op (op x1 (op x0 (op x1 x1))) x1) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e51 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (op x2 (op x0 x0)))) x0) = x2 := fun x0 x1 x2 => ((e46 x0 x1 x2) : (op (op (op (op x0 x1) x0) (op x0 (op x2 (op x0 x0)))) x0) = x2)
  have e52 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (op x0 (op (op x3 x0) (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op x0 h)), (e8 x0 x1 h)⟩) (op (op (op x0 x1) x0) (op x0 (op (op x3 x0) (op x0 x0)))) x3 (e8 x0 x1 (op (op x3 x0) (op x0 x0)))
  obtain ⟨d2, e53⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e53 x1 x0).symm : (op (op (op x0 x1) x0) (op x0 x1)) = (d2 x1 x0))
  have e55 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e53 x0 x1)) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (op (op (op (op (op x1 x0) x1) (op x1 x0)) x1) (op x1 x1))).trans ((e8 x1 x0 x0) : (op (op (op (op (op x1 x0) x1) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e56 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((e53 (op (op x0 x1) (op x1 x1)) x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = (op (op (op x1 (op (op x0 x1) (op x1 x1))) x1) (op x1 (op (op x0 x1) (op x1 x1))))).trans ((e52 x1 (op (op x0 x1) (op x1 x1)) x0) : (op (op (op x1 (op (op x0 x1) (op x1 x1))) x1) (op x1 (op (op x0 x1) (op x1 x1)))) = x0))
  have e75 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e10 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e49 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e84 : ∀ (x1 x2 : M), (op (d2 (op x2 (op x1 x1)) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e55 h x1)⟩) (op (d2 (op x2 (op x1 x1)) x1) x1) x2 (e55 (op x2 (op x1 x1)) x1)
  have e85 : ∀ (x0 x1 : M), (op (d2 (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => ((e84 x1 x0) : (op (d2 (op x0 (op x1 x1)) x1) x1) = x0)
  have e93 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e50 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e55 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) (op x1 x1)) x1) = (d1 x0 x1)))
  have e94 : ∀ (x1 x2 : M), (op (op (d2 x2 x1) x1) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 x1)), (e56 h x1)⟩) (op (op (d2 x2 x1) x1) (op x1 x1)) x2 (e56 (d2 x2 x1) x1)
  obtain ⟨d3, e95⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e97 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e95 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x1)) x1)).trans ((e56 x0 x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = x0))
  have e98 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e95 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op (d2 x0 x1) x1) (op x1 x1))).trans ((e94 x1 x0) : (op (op (d2 x0 x1) x1) (op x1 x1)) = x0))
  have e126 : ∀ (x0 x1 : M), (i2 (d2 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e54 x1 x0).symm) : (i2 (d2 x0 x1) x1) = (i2 (op (op (op x1 x0) x1) (op x1 x0)) x1)).trans ((e12 (op x1 x0) x1) : (i2 (op (op (op x1 x0) x1) (op x1 x0)) x1) = (op x1 x0)))
  have e142 : ∀ (x0 x1 : M), (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (op x0 (op x1 x1)) x1))) (e85 x0 x1).symm) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1))).trans ((e10 (d2 (op x0 (op x1 x1)) x1) x1) : (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e162 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e75 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e50 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e170 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x1))) (e93 x0 x1).symm) : (i1 (d1 x0 x1) (d2 x0 x1)) = (i1 (op (d2 x0 x1) x1) (d2 x0 x1))).trans ((e10 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) (d2 x0 x1)) = x1))
  have e176 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (i2 x1 x0) := fun x0 x1 => (((e126 (d3 x1 x0) x0).symm : (op x0 (d3 x1 x0)) = (i2 (d2 (d3 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e97 x1 x0)) : (i2 (d2 (d3 x1 x0) x0) x0) = (i2 x1 x0)))
  have e192 : ∀ (x0 x1 : M), (i1 (i2 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e176 x1 x0).symm) : (i1 (i2 x0 x1) x1) = (i1 (op x1 (d3 x0 x1)) x1)).trans ((e10 x1 (d3 x0 x1)) : (i1 (op x1 (d3 x0 x1)) x1) = (d3 x0 x1)))
  have e269 : ∀ (x0 x2 : M), (d2 (op x0 (op (i1 x0 x2) (i1 x0 x2))) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (op x0 (op h h)) h), (e142 x0 h)⟩) (d2 (op x0 (op (i1 x0 x2) (i1 x0 x2))) (i1 x0 x2)) x2 (e142 x0 (i1 x0 x2))
  obtain ⟨d4, e270⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (d2 (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e272 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e270 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d2 (op x0 (op x1 x1)) x1))).trans ((e142 x0 x1) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e273 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e270 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (d2 (op x0 (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1))).trans ((e269 x0 x1) : (d2 (op x0 (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1)) = x1))
  have e284 : ∀ (x0 x1 : M), (i2 x0 (i1 (d4 x1 x0) x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i2 x0 (i1 (d4 x1 x0) h))) (e272 x0 x1).symm) : (i2 x0 (i1 (d4 x1 x0) x1)) = (i2 x0 (i1 (d4 x1 x0) (i1 x0 (d4 x1 x0))))).trans ((e34 x0 (d4 x1 x0)) : (i2 x0 (i1 (d4 x1 x0) (i1 x0 (d4 x1 x0)))) = (i1 x0 (d4 x1 x0)))).trans ((e272 x0 x1) : (i1 x0 (d4 x1 x0)) = x1))
  have e289 : ∀ (x0 x1 : M), (d4 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x1 x0))) (e10 x1 x0).symm) : (d4 x0 (op x1 x0)) = (d4 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e273 (op x1 x0) x1) : (d4 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e290 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = (d4 (i2 x0 x1) x0) := fun x0 x1 => (((e273 x0 (op (i2 x0 x1) x1)).symm : (op (i2 x0 x1) x1) = (d4 (i1 x0 (op (i2 x0 x1) x1)) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e37 x0 x1)) : (d4 (i1 x0 (op (i2 x0 x1) x1)) x0) = (d4 (i2 x0 x1) x0)))
  have e294 : ∀ (x0 x1 : M), (d4 x0 (d1 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d1 x1 x0))) (e170 x1 x0).symm) : (d4 x0 (d1 x1 x0)) = (d4 (i1 (d1 x1 x0) (d2 x1 x0)) (d1 x1 x0))).trans ((e273 (d1 x1 x0) (d2 x1 x0)) : (d4 (i1 (d1 x1 x0) (d2 x1 x0)) (d1 x1 x0)) = (d2 x1 x0)))
  have e322 : ∀ (x0 x2 : M), (i1 (d4 (i2 x0 x2) x0) (i2 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(i1 (d4 h x0) h), (e284 x0 h)⟩) (i1 (d4 (i2 x0 x2) x0) (i2 x0 x2)) x2 (e284 x0 (i2 x0 x2))
  have e323 : ∀ (x0 x1 : M), (i1 (d4 (i2 x0 x1) x0) (i2 x0 x1)) = x1 := fun x0 x1 => ((e322 x0 x1) : (i1 (d4 (i2 x0 x1) x0) (i2 x0 x1)) = x1)
  have e325 : ∀ (x0 x1 : M), (i2 (d4 (i2 x0 x1) x0) (d3 x0 x1)) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (i2 (d4 (i2 x0 x1) x0) h)) (e192 x0 x1).symm) : (i2 (d4 (i2 x0 x1) x0) (d3 x0 x1)) = (i2 (d4 (i2 x0 x1) x0) (i1 (i2 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i2 (d4 (i2 x0 x1) x0) (i1 (i2 x0 x1) h))) (e323 x0 x1).symm) : (i2 (d4 (i2 x0 x1) x0) (i1 (i2 x0 x1) x1)) = (i2 (d4 (i2 x0 x1) x0) (i1 (i2 x0 x1) (i1 (d4 (i2 x0 x1) x0) (i2 x0 x1)))))).trans ((e34 (d4 (i2 x0 x1) x0) (i2 x0 x1)) : (i2 (d4 (i2 x0 x1) x0) (i1 (i2 x0 x1) (i1 (d4 (i2 x0 x1) x0) (i2 x0 x1)))) = (i1 (d4 (i2 x0 x1) x0) (i2 x0 x1)))).trans ((e323 x0 x1) : (i1 (d4 (i2 x0 x1) x0) (i2 x0 x1)) = x1))
  have e329 : ∀ (x0 x1 : M), (d4 x0 (d4 (i2 x1 x0) x1)) = (i2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d4 (i2 x1 x0) x1))) (e323 x1 x0).symm) : (d4 x0 (d4 (i2 x1 x0) x1)) = (d4 (i1 (d4 (i2 x1 x0) x1) (i2 x1 x0)) (d4 (i2 x1 x0) x1))).trans ((e273 (d4 (i2 x1 x0) x1) (i2 x1 x0)) : (d4 (i1 (d4 (i2 x1 x0) x1) (i2 x1 x0)) (d4 (i2 x1 x0) x1)) = (i2 x1 x0)))
  obtain ⟨d5, e373⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e375 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e373 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e162 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e383 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e375 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d5 x0 x1) x1) (op x1 x1))).trans ((e49 (d5 x0 x1) x1) : (op (d1 (d5 x0 x1) x1) (op x1 x1)) = (d5 x0 x1)))
  have e389 : ∀ (x0 x1 : M), (d2 (d5 x0 x1) x1) = (d4 x1 x0) := fun x0 x1 => (((e294 x1 (d5 x0 x1)).symm : (d2 (d5 x0 x1) x1) = (d4 x1 (d1 (d5 x0 x1) x1))).trans ((congrArg (fun (h : M) => (d4 x1 h)) (e375 x0 x1)) : (d4 x1 (d1 (d5 x0 x1) x1)) = (d4 x1 x0)))
  have e480 : ∀ (x0 x1 : M), (op x0 (d5 x1 x0)) = (i2 (d4 x0 x1) x0) := fun x0 x1 => (((e126 (d5 x1 x0) x0).symm : (op x0 (d5 x1 x0)) = (i2 (d2 (d5 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e389 x1 x0)) : (i2 (d2 (d5 x1 x0) x0) x0) = (i2 (d4 x0 x1) x0)))
  have e665 : ∀ (x0 x1 : M), (i2 (d4 (op x0 x1) (d2 x1 x0)) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i2 (d4 h (d2 x1 x0)) x1)) (e126 x1 x0).symm) : (i2 (d4 (op x0 x1) (d2 x1 x0)) x1) = (i2 (d4 (i2 (d2 x1 x0) x0) (d2 x1 x0)) x1)).trans ((congrArg (fun (h : M) => (i2 (d4 (i2 (d2 x1 x0) x0) (d2 x1 x0)) h)) (e98 x1 x0).symm) : (i2 (d4 (i2 (d2 x1 x0) x0) (d2 x1 x0)) x1) = (i2 (d4 (i2 (d2 x1 x0) x0) (d2 x1 x0)) (d3 (d2 x1 x0) x0)))).trans ((e325 (d2 x1 x0) x0) : (i2 (d4 (i2 (d2 x1 x0) x0) (d2 x1 x0)) (d3 (d2 x1 x0) x0)) = x0))
  obtain ⟨d6, e921⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d4 (op x0 x1) (d2 x1 x0)) := ⟨fun x0 x1 => (d4 (op x0 x1) (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e923 : ∀ (x0 x1 : M), (i2 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e921 x0 x1)) : (i2 (d6 x0 x1) x1) = (i2 (d4 (op x0 x1) (d2 x1 x0)) x1)).trans ((e665 x0 x1) : (i2 (d4 (op x0 x1) (d2 x1 x0)) x1) = x0))
  have e944 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d6 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e923 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (i2 (d6 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (i2 (d6 x0 x1) x1))) (e923 x0 x1).symm) : (op (op x0 x1) (i2 (d6 x0 x1) x1)) = (op (op (i2 (d6 x0 x1) x1) x1) (i2 (d6 x0 x1) x1)))).trans ((e11 (d6 x0 x1) x1) : (op (op (i2 (d6 x0 x1) x1) x1) (i2 (d6 x0 x1) x1)) = (d6 x0 x1)))
  have e949 : ∀ (x0 x1 : M), (d4 x0 (d6 x0 x1)) = (op x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 h (d6 x0 x1))) (e923 x0 x1).symm) : (d4 x0 (d6 x0 x1)) = (d4 (i2 (d6 x0 x1) x1) (d6 x0 x1))).trans ((e290 (d6 x0 x1) x1).symm : (d4 (i2 (d6 x0 x1) x1) (d6 x0 x1)) = (op (i2 (d6 x0 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e923 x0 x1)) : (op (i2 (d6 x0 x1) x1) x1) = (op x0 x1)))
  have e1311 : ∀ (x0 x1 x2 : M), (op (op (d6 x0 x1) (i2 (d4 x0 x2) x0)) x0) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op (d6 x0 x1) h) x0)) (e480 x0 x2).symm) : (op (op (d6 x0 x1) (i2 (d4 x0 x2) x0)) x0) = (op (op (d6 x0 x1) (op x0 (d5 x2 x0))) x0)).trans ((congrArg (fun (h : M) => (op (op (d6 x0 x1) (op x0 h)) x0)) (e383 x2 x0).symm) : (op (op (d6 x0 x1) (op x0 (d5 x2 x0))) x0) = (op (op (d6 x0 x1) (op x0 (op x2 (op x0 x0)))) x0))).trans ((congrArg (fun (h : M) => (op (op h (op x0 (op x2 (op x0 x0)))) x0)) (e944 x0 x1).symm) : (op (op (d6 x0 x1) (op x0 (op x2 (op x0 x0)))) x0) = (op (op (op (op x0 x1) x0) (op x0 (op x2 (op x0 x0)))) x0))).trans ((e51 x0 x1 x2) : (op (op (op (op x0 x1) x0) (op x0 (op x2 (op x0 x0)))) x0) = x2))
  have e1318 : ∀ (x0 x1 x3 : M), (i2 (d4 x0 (op (op (d6 x0 x1) x3) x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (d6 x0 x1) h) x0)) (fun (h : M) => ⟨(i2 (d4 x0 h) x0), (e1311 x0 x1 h)⟩) (i2 (d4 x0 (op (op (d6 x0 x1) x3) x0)) x0) x3 (e1311 x0 x1 (op (op (d6 x0 x1) x3) x0))
  have e1319 : ∀ (x0 x1 x2 : M), (i2 (op (d6 x0 x1) x2) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x0)) (e289 x0 (op (d6 x0 x1) x2)).symm) : (i2 (op (d6 x0 x1) x2) x0) = (i2 (d4 x0 (op (op (d6 x0 x1) x2) x0)) x0)).trans ((e1318 x0 x1 x2) : (i2 (d4 x0 (op (op (d6 x0 x1) x2) x0)) x0) = x2))
  have e1447 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => ((((((e949 x0 x1).symm : (op x0 x1) = (d4 x0 (d6 x0 x1))).trans ((congrArg (fun (h : M) => (d4 x0 h)) (e289 x2 (d6 x0 x1)).symm) : (d4 x0 (d6 x0 x1)) = (d4 x0 (d4 x2 (op (d6 x0 x1) x2))))).trans ((congrArg (fun (h : M) => (d4 x0 (d4 h (op (d6 x0 x1) x2)))) (e1319 x0 x1 x2).symm) : (d4 x0 (d4 x2 (op (d6 x0 x1) x2))) = (d4 x0 (d4 (i2 (op (d6 x0 x1) x2) x0) (op (d6 x0 x1) x2))))).trans ((e329 x0 (op (d6 x0 x1) x2)) : (d4 x0 (d4 (i2 (op (d6 x0 x1) x2) x0) (op (d6 x0 x1) x2))) = (i2 (op (d6 x0 x1) x2) x0))).trans ((e1319 x0 x1 x2) : (i2 (op (d6 x0 x1) x2) x0) = x2))
  intro ua ub
  exact (e1447 ua ua ua).symm.trans (e1447 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

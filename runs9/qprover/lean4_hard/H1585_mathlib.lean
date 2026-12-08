import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x2) x1) x2) x2) (op (op x0 x2) x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x2) x1) x2) x2) (op (op x0 x2) x0)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op (op (op (op (op c900 c910) c900) c910) c910) (op (op c900 c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c900 c910) c900) c910) c910) h) c910)) s2_4) : (op (op (op (op (op (op c900 c910) c900) c910) c910) (op (op c900 c910) c900)) c910) = (op (op (op (op (op (op c900 c910) c900) c910) c910) (op (op c901 c910) c901)) c910))).trans ((s2_3 c900 c910 c901) : (op (op (op (op (op (op c900 c910) c900) c910) c910) (op (op c901 c910) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) x1) (op (op x2 x1) x2)) x1)) (s4_6 x0 x1).symm) : (op (op (op (op x0 x1) x1) (op (op x2 x1) x2)) x1) = (op (op (op (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) x1) x1) (op (op x2 x1) x2)) x1)).trans ((s4_5 (i1 x0 x1) x1 x2) : (op (op (op (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) x1) x1) (op (op x2 x1) x2)) x1) = x2))
    have s4_28 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op (op x2 x1) x2)) x1)) (s4_13 x0 x1 x0).symm) : (op (op (op x0 x1) (op (op x2 x1) x2)) x1) = (op (op (op (op (op (op (op x0 x1) x1) (op (op x0 x1) x0)) x1) x1) (op (op x2 x1) x2)) x1)).trans ((s4_13 (op (op (op x0 x1) x1) (op (op x0 x1) x0)) x1 x2) : (op (op (op (op (op (op (op x0 x1) x1) (op (op x0 x1) x0)) x1) x1) (op (op x2 x1) x2)) x1) = x2))
    have s4_56 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (op x1 x2) x1)) x2)) (s4_28 x0 x2 x0).symm) : (op (op x0 (op (op x1 x2) x1)) x2) = (op (op (op (op (op x0 x2) (op (op x0 x2) x0)) x2) (op (op x1 x2) x1)) x2)).trans ((s4_28 (op (op x0 x2) (op (op x0 x2) x0)) x2 x1) : (op (op (op (op (op x0 x2) (op (op x0 x2) x0)) x2) (op (op x1 x2) x1)) x2) = x1))
    have s4_86 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s4_56 x0 x0 (op (op x2 x1) x2)).symm) : (op x0 x1) = (op (op (op x0 (op (op x0 (op (op x2 x1) x2)) x0)) (op (op x2 x1) x2)) x1)).trans ((s4_56 (op x0 (op (op x0 (op (op x2 x1) x2)) x0)) x2 x1) : (op (op (op x0 (op (op x0 (op (op x2 x1) x2)) x0)) (op (op x2 x1) x2)) x1) = x2))
    exact (((s4_86 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_86 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op (op c900 c910) c900) c910) = (op (op (op c901 c910) c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (op x0 (i2 x1 x0)) x0) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 (i2 x1 x0)) x0) = x1)
    have s6_27 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) x1) (op (op x2 x1) x2)) x1)) (s6_8 x0 x1).symm) : (op (op (op (op x0 x1) x1) (op (op x2 x1) x2)) x1) = (op (op (op (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) x1) x1) (op (op x2 x1) x2)) x1)).trans ((s6_7 (i1 x0 x1) x1 x2) : (op (op (op (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) x1) x1) (op (op x2 x1) x2)) x1) = x2))
    have s6_35 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op (op x2 x1) x2)) x1)) (s6_10 x1 x0).symm) : (op (op (op x0 x1) (op (op x2 x1) x2)) x1) = (op (op (op (op (op x1 (i2 x0 x1)) x1) x1) (op (op x2 x1) x2)) x1)).trans ((s6_27 (op x1 (i2 x0 x1)) x1 x2) : (op (op (op (op (op x1 (i2 x0 x1)) x1) x1) (op (op x2 x1) x2)) x1) = x2))
    have s6_45 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (op x1 x2) x1)) x2)) (s6_10 x2 x0).symm) : (op (op x0 (op (op x1 x2) x1)) x2) = (op (op (op (op x2 (i2 x0 x2)) x2) (op (op x1 x2) x1)) x2)).trans ((s6_35 (op x2 (i2 x0 x2)) x2 x1) : (op (op (op (op x2 (i2 x0 x2)) x2) (op (op x1 x2) x1)) x2) = x1))
    have s6_56 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_10 (op (op x2 x1) x2) x0).symm) : (op x0 x1) = (op (op (op (op (op x2 x1) x2) (i2 x0 (op (op x2 x1) x2))) (op (op x2 x1) x2)) x1)).trans ((s6_45 (op (op (op x2 x1) x2) (i2 x0 (op (op x2 x1) x2))) x2 x1) : (op (op (op (op (op x2 x1) x2) (i2 x0 (op (op x2 x1) x2))) (op (op x2 x1) x2)) x1) = x2))
    exact (((s6_56 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_56 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i3 x2 x1) x1) (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op (op x0 x1) x0) x1) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op (op x0 x1) x0) x1) x1) x0 (e6 x1 (op (op (op x0 x1) x0) x1))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2)
  have e9 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op (op x0 (i2 x1 x0)) x0) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 (i2 x1 x0)) x0) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op (op x0 x1) x0) x1) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op (op x0 x1) x0) x1) x1) = x0)
  have e19 : ∀ (x0 x1 : M), (i1 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i2 x0 x1))) (e11 x1 x0).symm) : (i1 x0 (i2 x0 x1)) = (i1 (op (op x1 (i2 x0 x1)) x1) (i2 x0 x1))).trans ((e10 x1 (i2 x0 x1)) : (i1 (op (op x1 (i2 x0 x1)) x1) (i2 x0 x1)) = x1))
  have e24 : ∀ (x0 x2 : M), (i2 x0 (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(i2 x0 h), (e19 x0 h)⟩) (i2 x0 (i1 x0 x2)) x2 (e19 x0 (i1 x0 x2))
  have e25 : ∀ (x0 x1 : M), (i2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => ((e24 x0 x1) : (i2 x0 (i1 x0 x1)) = x1)
  have e30 : ∀ (x1 x2 : M), (op (op (op (i3 x2 x1) x1) (i3 x2 x1)) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 h x1)) (fun (h : M) => ⟨(op (op (op h x1) h) x1), (e14 h x1)⟩) (op (op (op (i3 x2 x1) x1) (i3 x2 x1)) x1) x2 (e14 (i3 x2 x1) x1)
  obtain ⟨d1, e31⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x1), fun x0 x1 => rfl⟩
  have e32 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (d1 x0 x1) := fun x0 x1 => ((e31 x0 x1).symm : (op (op (op x0 x1) x0) x1) = (d1 x0 x1))
  have e33 : ∀ (x0 x1 : M), (i3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1)) (e31 x0 x1)) : (i3 (d1 x0 x1) x1) = (i3 (op (op (op x0 x1) x0) x1) x1)).trans ((e14 x0 x1) : (i3 (op (op (op x0 x1) x0) x1) x1) = x0))
  have e34 : ∀ (x0 x1 : M), (d1 (i3 x0 x1) x1) = x0 := fun x0 x1 => (((e31 (i3 x0 x1) x1) : (d1 (i3 x0 x1) x1) = (op (op (op (i3 x0 x1) x1) (i3 x0 x1)) x1)).trans ((e30 x1 x0) : (op (op (op (i3 x0 x1) x1) (i3 x0 x1)) x1) = x0))
  have e40 : ∀ (x0 x1 : M), (i3 (op x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) x1)) (e9 x0 x1).symm) : (i3 (op x0 x1) x1) = (i3 (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) x1) x1)).trans ((e14 (i1 x0 x1) x1) : (i3 (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) x1) x1) = (i1 x0 x1)))
  have e45 : ∀ (x0 x1 : M), (op x0 (i2 x0 x1)) = (d1 x1 (i2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i2 x0 x1))) (e11 x1 x0).symm) : (op x0 (i2 x0 x1)) = (op (op (op x1 (i2 x0 x1)) x1) (i2 x0 x1))).trans ((e32 x1 (i2 x0 x1)) : (op (op (op x1 (i2 x0 x1)) x1) (i2 x0 x1)) = (d1 x1 (i2 x0 x1))))
  have e53 : ∀ (x0 x1 : M), (i1 (op x0 (i2 x1 x0)) x0) = (i3 x1 x0) := fun x0 x1 => (((e40 (op x0 (i2 x1 x0)) x0).symm : (i1 (op x0 (i2 x1 x0)) x0) = (i3 (op (op x0 (i2 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (e11 x0 x1)) : (i3 (op (op x0 (i2 x1 x0)) x0) x0) = (i3 x1 x0)))
  have e65 : ∀ (x0 x1 : M), (i2 (op x0 (i2 x1 x0)) (i3 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 (i2 x1 x0)) h)) (e53 x0 x1).symm) : (i2 (op x0 (i2 x1 x0)) (i3 x1 x0)) = (i2 (op x0 (i2 x1 x0)) (i1 (op x0 (i2 x1 x0)) x0))).trans ((e25 (op x0 (i2 x1 x0)) x0) : (i2 (op x0 (i2 x1 x0)) (i1 (op x0 (i2 x1 x0)) x0)) = x0))
  have e70 : ∀ (x0 x1 : M), (i2 (op x0 (i2 (d1 x1 x0) x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 (i2 (d1 x1 x0) x0)) h)) (e33 x1 x0).symm) : (i2 (op x0 (i2 (d1 x1 x0) x0)) x1) = (i2 (op x0 (i2 (d1 x1 x0) x0)) (i3 (d1 x1 x0) x0))).trans ((e65 x0 (d1 x1 x0)) : (i2 (op x0 (i2 (d1 x1 x0) x0)) (i3 (d1 x1 x0) x0)) = x0))
  have e75 : ∀ (x1 x2 : M), (op (i2 x2 x1) (i2 (d1 x1 (i2 x2 x1)) (i2 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(op h (i2 (d1 x1 h) h)), (e70 h x1)⟩) (op (i2 x2 x1) (i2 (d1 x1 (i2 x2 x1)) (i2 x2 x1))) x2 (e70 (i2 x2 x1) x1)
  obtain ⟨d2, e76⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i2 (d1 x1 x0) x0)) := ⟨fun x0 x1 => (op x0 (i2 (d1 x1 x0) x0)), fun x0 x1 => rfl⟩
  have e78 : ∀ (x0 x1 : M), (i2 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e76 x0 x1)) : (i2 (d2 x0 x1) x1) = (i2 (op x0 (i2 (d1 x1 x0) x0)) x1)).trans ((e70 x0 x1) : (i2 (op x0 (i2 (d1 x1 x0) x0)) x1) = x0))
  have e79 : ∀ (x0 x1 : M), (d2 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((e76 (i2 x0 x1) x1) : (d2 (i2 x0 x1) x1) = (op (i2 x0 x1) (i2 (d1 x1 (i2 x0 x1)) (i2 x0 x1)))).trans ((e75 x1 x0) : (op (i2 x0 x1) (i2 (d1 x1 (i2 x0 x1)) (i2 x0 x1))) = x0))
  have e83 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e78 x1 x0).symm) : (op (op x0 x1) x0) = (op (op x0 (i2 (d2 x1 x0) x0)) x0)).trans ((e11 x0 (d2 x1 x0)) : (op (op x0 (i2 (d2 x1 x0) x0)) x0) = (d2 x1 x0)))
  have e85 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e78 x0 x1).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i2 (d2 x0 x1) x1))).trans ((e45 (d2 x0 x1) x1) : (op (d2 x0 x1) (i2 (d2 x0 x1) x1)) = (d1 x1 (i2 (d2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e78 x0 x1)) : (d1 x1 (i2 (d2 x0 x1) x1)) = (d1 x1 x0)))
  have e89 : ∀ (x0 x1 : M), (d2 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x1 x0))) (e25 x1 x0).symm) : (d2 x0 (i1 x1 x0)) = (d2 (i2 x1 (i1 x1 x0)) (i1 x1 x0))).trans ((e79 x1 (i1 x1 x0)) : (d2 (i2 x1 (i1 x1 x0)) (i1 x1 x0)) = x1))
  have e99 : ∀ (x0 x1 : M), (op (d1 x0 (i2 x1 x0)) x1) = (d2 (i2 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e45 x1 x0).symm) : (op (d1 x0 (i2 x1 x0)) x1) = (op (op x1 (i2 x1 x0)) x1)).trans ((e83 x1 (i2 x1 x0)) : (op (op x1 (i2 x1 x0)) x1) = (d2 (i2 x1 x0) x1)))
  have e325 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1) x1) (d2 x1 x2)) x1) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op (op (d1 x0 x1) x1) h) x1)) (e83 x2 x1).symm) : (op (op (op (d1 x0 x1) x1) (d2 x1 x2)) x1) = (op (op (op (d1 x0 x1) x1) (op (op x2 x1) x2)) x1)).trans ((congrArg (fun (h : M) => (op (op (op h x1) (op (op x2 x1) x2)) x1)) (e85 x1 x0).symm) : (op (op (op (d1 x0 x1) x1) (op (op x2 x1) x2)) x1) = (op (op (op (op (d2 x1 x0) x1) x1) (op (op x2 x1) x2)) x1))).trans ((congrArg (fun (h : M) => (op (op (op (op h x1) x1) (op (op x2 x1) x2)) x1)) (e83 x0 x1).symm) : (op (op (op (op (d2 x1 x0) x1) x1) (op (op x2 x1) x2)) x1) = (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1))).trans ((e8 x0 x1 x2) : (op (op (op (op (op (op x0 x1) x0) x1) x1) (op (op x2 x1) x2)) x1) = x2))
  have e332 : ∀ (x0 x1 x3 : M), (d2 x1 (op (op (op (d1 x0 x1) x1) x3) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (d1 x0 x1) x1) h) x1)) (fun (h : M) => ⟨(d2 x1 h), (e325 x0 x1 h)⟩) (d2 x1 (op (op (op (d1 x0 x1) x1) x3) x1)) x3 (e325 x0 x1 (op (op (op (d1 x0 x1) x1) x3) x1))
  have e333 : ∀ (x0 x1 x2 : M), (d2 x0 (op (op (op (d1 x1 x0) x0) x2) x0)) = x2 := fun x0 x1 x2 => ((e332 x1 x0 x2) : (d2 x0 (op (op (op (d1 x1 x0) x0) x2) x0)) = x2)
  have e334 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d2 x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (d2 x1 x2)) x1)) (e34 x0 x1).symm) : (op (op (op x0 x1) (d2 x1 x2)) x1) = (op (op (op (d1 (i3 x0 x1) x1) x1) (d2 x1 x2)) x1)).trans ((e325 (i3 x0 x1) x1 x2) : (op (op (op (d1 (i3 x0 x1) x1) x1) (d2 x1 x2)) x1) = x2))
  have e521 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x0) = x1 := fun x0 x1 => ((((e85 x0 (d2 x0 x1)).symm : (d1 (d2 x0 x1) x0) = (op (d2 x0 (d2 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e83 (d2 x0 x1) x0).symm) : (op (d2 x0 (d2 x0 x1)) x0) = (op (op (op (d2 x0 x1) x0) (d2 x0 x1)) x0))).trans ((e334 (d2 x0 x1) x0 x1) : (op (op (op (d2 x0 x1) x0) (d2 x0 x1)) x0) = x1))
  have e547 : ∀ (x0 x2 : M), (d2 x0 (d1 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(d2 x0 h), (e521 x0 h)⟩) (d2 x0 (d1 x2 x0)) x2 (e521 x0 (d1 x2 x0))
  have e548 : ∀ (x0 x1 : M), (d2 x0 (d1 x1 x0)) = x1 := fun x0 x1 => ((e547 x0 x1) : (d2 x0 (d1 x1 x0)) = x1)
  have e549 : ∀ (x0 x1 : M), (i3 x0 x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1)) (e521 x1 x0).symm) : (i3 x0 x1) = (i3 (d1 (d2 x1 x0) x1) x1)).trans ((e33 (d2 x1 x0) x1) : (i3 (d1 (d2 x1 x0) x1) x1) = (d2 x1 x0)))
  have e550 : ∀ (x0 x1 : M), (d1 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i2 x0 x1))) (e79 x0 x1).symm) : (d1 x0 (i2 x0 x1)) = (d1 (d2 (i2 x0 x1) x1) (i2 x0 x1))).trans ((e521 (i2 x0 x1) x1) : (d1 (d2 (i2 x0 x1) x1) (i2 x0 x1)) = x1))
  have e551 : ∀ (x0 x1 : M), (i1 x0 x1) = (d1 x0 x1) := fun x0 x1 => (((e521 x1 (i1 x0 x1)).symm : (i1 x0 x1) = (d1 (d2 x1 (i1 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e89 x1 x0)) : (d1 (d2 x1 (i1 x0 x1)) x1) = (d1 x0 x1)))
  have e577 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op h x0)) (e550 x0 x0).symm) : (op x0 x0) = (op (d1 x0 (i2 x0 x0)) x0)).trans ((e99 x0 x0) : (op (d1 x0 (i2 x0 x0)) x0) = (d2 (i2 x0 x0) x0))).trans ((e79 x0 x0) : (d2 (i2 x0 x0) x0) = x0))
  have e586 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => ((((e83 x0 x0).symm : (d2 x0 x0) = (op (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e577 x0)) : (op (op x0 x0) x0) = (op x0 x0))).trans ((e577 x0) : (op x0 x0) = x0))
  have e594 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = x1 := fun x0 x1 => ((((e83 x0 (d2 x0 x1)).symm : (d2 (d2 x0 x1) x0) = (op (op x0 (d2 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (op (op h (d2 x0 x1)) x0)) (e577 x0).symm) : (op (op x0 (d2 x0 x1)) x0) = (op (op (op x0 x0) (d2 x0 x1)) x0))).trans ((e334 x0 x0 x1) : (op (op (op x0 x0) (d2 x0 x1)) x0) = x1))
  have e597 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => ((((e85 x0 x0).symm : (d1 x0 x0) = (op (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e586 x0)) : (op (d2 x0 x0) x0) = (op x0 x0))).trans ((e577 x0) : (op x0 x0) = x0))
  have e606 : ∀ (x0 x1 : M), (d2 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d2 x0 h)) (e83 x0 x1).symm) : (d2 x0 (d2 x1 x0)) = (d2 x0 (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (d2 x0 (op (op h x1) x0))) (e577 x0).symm) : (d2 x0 (op (op x0 x1) x0)) = (d2 x0 (op (op (op x0 x0) x1) x0)))).trans ((congrArg (fun (h : M) => (d2 x0 (op (op (op h x0) x1) x0))) (e597 x0).symm) : (d2 x0 (op (op (op x0 x0) x1) x0)) = (d2 x0 (op (op (op (d1 x0 x0) x0) x1) x0)))).trans ((e333 x0 x0 x1) : (d2 x0 (op (op (op (d1 x0 x0) x0) x1) x0)) = x1))
  have e630 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((e594 x1 (d1 x0 x1)).symm : (d1 x0 x1) = (d2 (d2 x1 (d1 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e548 x1 x0)) : (d2 (d2 x1 (d1 x0 x1)) x1) = (d2 x0 x1)))
  have e654 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((((e549 (op x1 x0) x0).symm : (d2 x0 (op x1 x0)) = (i3 (op x1 x0) x0)).trans ((e40 x1 x0) : (i3 (op x1 x0) x0) = (i1 x1 x0))).trans ((e551 x1 x0) : (i1 x1 x0) = (d1 x1 x0))).trans ((e630 x1 x0) : (d1 x1 x0) = (d2 x1 x0)))
  have e655 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => ((((e654 x0 (op x0 x1)).symm : (d2 (op x0 x1) x0) = (d2 x0 (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e83 x0 x1)) : (d2 x0 (op (op x0 x1) x0)) = (d2 x0 (d2 x1 x0)))).trans ((e606 x0 x1) : (d2 x0 (d2 x1 x0)) = x1))
  have e667 : ∀ (x0 x2 : M), (op x0 (d2 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op x0 h), (e655 x0 h)⟩) (op x0 (d2 x2 x0)) x2 (e655 x0 (d2 x2 x0))
  have e668 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => ((e667 x0 x1) : (op x0 (d2 x1 x0)) = x1)
  have e687 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e594 x1 x0).symm : x0 = (d2 (d2 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 (d2 x1 x0) h)) (e668 x0 x1).symm) : (d2 (d2 x1 x0) x1) = (d2 (d2 x1 x0) (op x0 (d2 x1 x0))))).trans ((e654 (d2 x1 x0) x0) : (d2 (d2 x1 x0) (op x0 (d2 x1 x0))) = (d2 x0 (d2 x1 x0)))).trans ((e606 x0 x1) : (d2 x0 (d2 x1 x0)) = x1))
  intro ua ub
  exact (e687 ua ua).symm.trans (e687 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x2) x1) x2) x2) (op (op x0 x2) x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

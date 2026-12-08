import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x0)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x0)) x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1)
    have s2_4 : (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901) := (hyp : (op (op c900 (op c910 c900)) c900) = (op (op c901 (op c910 c901)) c901))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (s2_3 x1 x2 x0).symm) : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op x0 x2)) x2)) x1) x1)) x1)) x0) x0)).trans ((s2_3 x0 x1 (op (op x1 (op (op x2 (op x0 x2)) x2)) x1)) : (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op x0 x2)) x2)) x1) x1)) x1)) x0) x0) = x1))
    have s2_8 : c900 = c901 := ((((s2_5 c900 c900 (op c910 c900)).symm : c900 = (op (op (op c900 (op (op c900 (op c910 c900)) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 (op c910 c900)) c900)) c900) c900) = (op (op (op c900 (op (op c901 (op c910 c901)) c901)) c900) c900))).trans ((s2_5 c900 c901 (op c910 c901)) : (op (op (op c900 (op (op c901 (op c910 c901)) c901)) c900) c900) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x0)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x1 x0)) x0) x1) x0 (e2 x1 (op (op x0 (op x1 x0)) x0))
  have j4 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1)
    have s4_8 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (s4_5 x1 x2 x0).symm) : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op x0 x2)) x2)) x1) x1)) x1)) x0) x0)).trans ((s4_5 x0 x1 (op (op x1 (op (op x2 (op x0 x2)) x2)) x1)) : (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op x0 x2)) x2)) x1) x1)) x1)) x0) x0) = x1))
    have s4_14 : c900 = c901 := ((((s4_12 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 c900) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s4_8) : (op (op (op c900 (op (op c900 c900) c900)) c900) c900) = (op (op (op c900 (op (op c901 c901) c901)) c900) c900))).trans ((s4_12 c900 c901 c901) : (op (op (op c900 (op (op c901 c901) c901)) c900) c900) = c901))
    exact (s4_14 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => j4 (i2 (op (op x0 x0) x0)) x0 (e4 (op (op x0 x0) x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1)
    have s6_12 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s6_18 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (s6_7 x1 x2 x0).symm) : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op x0 x2)) x2)) x1) x1)) x1)) x0) x0)).trans ((s6_7 x0 x1 (op (op x1 (op (op x2 (op x0 x2)) x2)) x1)) : (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op x0 x2)) x2)) x1) x1)) x1)) x0) x0) = x1))
    have s6_22 : c900 = c901 := ((((s6_18 c900 c900 c910).symm : c900 = (op (op (op c900 (op (op c900 c910) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s6_12) : (op (op (op c900 (op (op c900 c910) c900)) c900) c900) = (op (op (op c900 (op (op c901 c910) c901)) c900) c900))).trans ((s6_18 c900 c901 c910) : (op (op (op c900 (op (op c901 c910) c901)) c900) c900) = c901))
    exact (s6_22 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x0 x1) x0) x1) x0 (e6 x1 (op (op x0 x1) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x0)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x1 x0)) x0) x1) = x0)
  have e12 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => ((e5 x0) : (i2 (op (op x0 x0) x0)) = x0)
  have e13 : ∀ (x0 x1 : M), (op (op (i3 x0 x1) x1) (i3 x0 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (op (i3 x0 x1) x1) (i3 x0 x1)) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op x0 x1) x0) x1) = x0)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e16 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e16 x0)) : (i2 (d1 x0)) = (i2 (op (op x0 x0) x0))).trans ((e12 x0) : (i2 (op (op x0 x0) x0)) = x0))
  have e26 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h (op x1 h)) h), (e10 h x1)⟩) (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) (i1 x2 x1)) x2 (e10 (i1 x2 x1) x1)
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x0) = (d2 x0 x1) := fun x0 x1 => ((e27 x0 x1).symm : (op (op x0 (op x1 x0)) x0) = (d2 x0 x1))
  have e30 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e27 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (i1 x0 x1))).trans ((e26 x1 x0) : (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (i1 x0 x1)) = x0))
  have e35 : ∀ (x0 x1 : M), (i3 (d2 x0 x1) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (op x1 x0))) (e28 x0 x1).symm) : (i3 (d2 x0 x1) (op x1 x0)) = (i3 (op (op x0 (op x1 x0)) x0) (op x1 x0))).trans ((e14 x0 (op x1 x0)) : (i3 (op (op x0 (op x1 x0)) x0) (op x1 x0)) = x0))
  have e40 : ∀ (x0 x1 : M), (i3 (d2 x0 (op x0 (op x1 x0))) (d2 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (d2 x0 (op x0 (op x1 x0))) h)) (e28 x0 x1).symm) : (i3 (d2 x0 (op x0 (op x1 x0))) (d2 x0 x1)) = (i3 (d2 x0 (op x0 (op x1 x0))) (op (op x0 (op x1 x0)) x0))).trans ((e35 x0 (op x0 (op x1 x0))) : (i3 (d2 x0 (op x0 (op x1 x0))) (op (op x0 (op x1 x0)) x0)) = x0))
  have e56 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d2 x1 x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e28 x1 x2).symm) : (op (op (op x0 (d2 x1 x2)) x0) x0) = (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0)).trans ((e8 x0 x1 x2) : (op (op (op x0 (op (op x1 (op x2 x1)) x1)) x0) x0) = x1))
  obtain ⟨d3, e58⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (d2 x0 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d2 x0 x0)) x1), fun x0 x1 => rfl⟩
  have e59 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x1)) x0) = (d3 x1 x0) := fun x0 x1 => ((e58 x1 x0).symm : (op (op x0 (d2 x1 x1)) x0) = (d3 x1 x0))
  have e60 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e58 x0 x1)) : (op (d3 x0 x1) x1) = (op (op (op x1 (d2 x0 x0)) x1) x1)).trans ((e56 x1 x0 x0) : (op (op (op x1 (d2 x0 x0)) x1) x1) = x0))
  have e65 : ∀ (x0 x2 x3 : M), (d2 (op (op (op x0 x3) x0) x0) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d2 h x2), (e56 x0 h x2)⟩) (d2 (op (op (op x0 x3) x0) x0) x2) x3 (e56 x0 (op (op (op x0 x3) x0) x0) x2)
  have e66 : ∀ (x0 x1 x2 : M), (d2 (op (op (op x0 x1) x0) x0) x2) = x1 := fun x0 x1 x2 => ((e65 x0 x2 x1) : (d2 (op (op (op x0 x1) x0) x0) x2) = x1)
  have e74 : ∀ (x0 x1 x2 : M), (op x0 (i3 x0 (d2 x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i3 x0 (d2 x1 x2)))) (e13 x0 (d2 x1 x2)).symm) : (op x0 (i3 x0 (d2 x1 x2))) = (op (op (op (i3 x0 (d2 x1 x2)) (d2 x1 x2)) (i3 x0 (d2 x1 x2))) (i3 x0 (d2 x1 x2)))).trans ((e56 (i3 x0 (d2 x1 x2)) x1 x2) : (op (op (op (i3 x0 (d2 x1 x2)) (d2 x1 x2)) (i3 x0 (d2 x1 x2))) (i3 x0 (d2 x1 x2))) = x1))
  have e137 : ∀ (x0 x1 : M), (d2 (op (d1 x0) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x0) x1)) (e17 x0).symm) : (d2 (op (d1 x0) x0) x1) = (d2 (op (op (op x0 x0) x0) x0) x1)).trans ((e66 x0 x0 x1) : (d2 (op (op (op x0 x0) x0) x0) x1) = x0))
  have e148 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e56 x0 x0 x2).symm) : (d2 x0 x1) = (d2 (op (op (op x0 (d2 x0 x2)) x0) x0) x1)).trans ((e66 x0 (d2 x0 x2) x1) : (d2 (op (op (op x0 (d2 x0 x2)) x0) x0) x1) = (d2 x0 x2)))
  have e152 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => ((((e66 x0 (d2 x0 x0) x1).symm : (d2 x0 x0) = (d2 (op (op (op x0 (d2 x0 x0)) x0) x0) x1)).trans ((congrArg (fun (h : M) => (d2 (op h x0) x1)) (e59 x0 x0)) : (d2 (op (op (op x0 (d2 x0 x0)) x0) x0) x1) = (d2 (op (d3 x0 x0) x0) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e60 x0 x0)) : (d2 (op (d3 x0 x0) x0) x1) = (d2 x0 x1)))
  have e159 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e148 (i1 x0 x1) x1 x2).symm : (d2 (i1 x0 x1) x2) = (d2 (i1 x0 x1) x1)).trans ((e30 x0 x1) : (d2 (i1 x0 x1) x1) = x0))
  have e180 : ∀ (x0 x1 : M), (i1 x0 x1) = (i3 x0 x0) := fun x0 x1 => ((((e40 (i1 x0 x1) x0).symm : (i1 x0 x1) = (i3 (d2 (i1 x0 x1) (op (i1 x0 x1) (op x0 (i1 x0 x1)))) (d2 (i1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (i3 h (d2 (i1 x0 x1) x0))) (e159 x0 x1 (op (i1 x0 x1) (op x0 (i1 x0 x1))))) : (i3 (d2 (i1 x0 x1) (op (i1 x0 x1) (op x0 (i1 x0 x1)))) (d2 (i1 x0 x1) x0)) = (i3 x0 (d2 (i1 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e159 x0 x1 x0)) : (i3 x0 (d2 (i1 x0 x1) x0)) = (i3 x0 x0)))
  have e187 : ∀ (x0 x1 : M), (d2 (i3 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e180 x0 x0).symm) : (d2 (i3 x0 x0) x1) = (d2 (i1 x0 x0) x1)).trans ((e159 x0 x0 x1) : (d2 (i1 x0 x0) x1) = x0))
  have e206 : ∀ (x0 : M), (op (d1 x0) x0) = (i3 x0 x0) := fun x0 => ((((e40 (op (d1 x0) x0) x0).symm : (op (d1 x0) x0) = (i3 (d2 (op (d1 x0) x0) (op (op (d1 x0) x0) (op x0 (op (d1 x0) x0)))) (d2 (op (d1 x0) x0) x0))).trans ((congrArg (fun (h : M) => (i3 h (d2 (op (d1 x0) x0) x0))) (e137 x0 (op (op (d1 x0) x0) (op x0 (op (d1 x0) x0))))) : (i3 (d2 (op (d1 x0) x0) (op (op (d1 x0) x0) (op x0 (op (d1 x0) x0)))) (d2 (op (d1 x0) x0) x0)) = (i3 x0 (d2 (op (d1 x0) x0) x0)))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e137 x0 x0)) : (i3 x0 (d2 (op (d1 x0) x0) x0)) = (i3 x0 x0)))
  have e227 : ∀ (x0 : M), (op (d2 x0 x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op h x0)) (e152 x0 (op x0 (op x0 x0)))) : (op (d2 x0 x0) x0) = (op (d2 x0 (op x0 (op x0 x0))) x0)).trans ((congrArg (fun (h : M) => (op (d2 x0 (op x0 (op x0 x0))) h)) (e40 x0 x0).symm) : (op (d2 x0 (op x0 (op x0 x0))) x0) = (op (d2 x0 (op x0 (op x0 x0))) (i3 (d2 x0 (op x0 (op x0 x0))) (d2 x0 x0))))).trans ((e74 (d2 x0 (op x0 (op x0 x0))) x0 x0) : (op (d2 x0 (op x0 (op x0 x0))) (i3 (d2 x0 (op x0 (op x0 x0))) (d2 x0 x0))) = x0))
  have e239 : ∀ (x0 : M), (d2 x0 x0) = (d1 x0) := fun x0 => (((((e152 x0 (d2 x0 x0)) : (d2 x0 x0) = (d2 x0 (d2 x0 x0))).trans ((e28 x0 (d2 x0 x0)).symm : (d2 x0 (d2 x0 x0)) = (op (op x0 (op (d2 x0 x0) x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e227 x0)) : (op (op x0 (op (d2 x0 x0) x0)) x0) = (op (op x0 x0) x0))).trans ((e17 x0) : (op (op x0 x0) x0) = (d1 x0)))
  have e255 : ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0) := fun x0 x1 => (((e148 x0 x0 x1).symm : (d2 x0 x1) = (d2 x0 x0)).trans ((e239 x0) : (d2 x0 x0) = (d1 x0)))
  have e258 : ∀ (x0 : M), (d1 (i3 x0 x0)) = x0 := fun x0 => (((e239 (i3 x0 x0)).symm : (d1 (i3 x0 x0)) = (d2 (i3 x0 x0) (i3 x0 x0))).trans ((e187 x0 (i3 x0 x0)) : (d2 (i3 x0 x0) (i3 x0 x0)) = x0))
  have e262 : ∀ (x0 x1 : M), (op x0 (i3 x0 (d1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (i3 x0 h))) (e239 x1).symm) : (op x0 (i3 x0 (d1 x1))) = (op x0 (i3 x0 (d2 x1 x1)))).trans ((e74 x0 x1 x1) : (op x0 (i3 x0 (d2 x1 x1))) = x1))
  have e274 : ∀ (x0 : M), (i3 x0 x0) = (i2 x0) := fun x0 => (((e18 (i3 x0 x0)).symm : (i3 x0 x0) = (i2 (d1 (i3 x0 x0)))).trans ((congrArg (fun (h : M) => (i2 h)) (e258 x0)) : (i2 (d1 (i3 x0 x0))) = (i2 x0)))
  have e280 : ∀ (x0 : M), (i2 x0) = x0 := fun x0 => (((((e274 x0).symm : (i2 x0) = (i3 x0 x0)).trans ((e206 x0).symm : (i3 x0 x0) = (op (d1 x0) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e255 x0 x0).symm) : (op (d1 x0) x0) = (op (d2 x0 x0) x0))).trans ((e227 x0) : (op (d2 x0 x0) x0) = x0))
  have e281 : ∀ (x0 : M), (d1 x0) = x0 := fun x0 => (((e280 (d1 x0)).symm : (d1 x0) = (i2 (d1 x0))).trans ((e18 x0) : (i2 (d1 x0)) = x0))
  have e284 : ∀ (x0 x1 : M), (op x0 (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (i3 x0 h))) (e281 x1).symm) : (op x0 (i3 x0 x1)) = (op x0 (i3 x0 (d1 x1)))).trans ((e262 x0 x1) : (op x0 (i3 x0 (d1 x1))) = x1))
  have e285 : ∀ (x0 x2 : M), (i3 x0 (op x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i3 x0 h), (e284 x0 h)⟩) (i3 x0 (op x0 x2)) x2 (e284 x0 (op x0 x2))
  have e286 : ∀ (x0 x1 : M), (i3 x0 (op x0 x1)) = x1 := fun x0 x1 => ((e285 x0 x1) : (i3 x0 (op x0 x1)) = x1)
  have e294 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((e281 x0).symm : x0 = (d1 x0)).trans ((e255 x0 x1).symm : (d1 x0) = (d2 x0 x1))).trans ((e28 x0 x1).symm : (d2 x0 x1) = (op (op x0 (op x1 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e286 x1 x0).symm) : (op (op x0 (op x1 x0)) x0) = (op (op x0 (op x1 x0)) (i3 x1 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op (op h (op x1 x0)) (i3 x1 (op x1 x0)))) (e286 x1 x0).symm) : (op (op x0 (op x1 x0)) (i3 x1 (op x1 x0))) = (op (op (i3 x1 (op x1 x0)) (op x1 x0)) (i3 x1 (op x1 x0))))).trans ((e13 x1 (op x1 x0)) : (op (op (i3 x1 (op x1 x0)) (op x1 x0)) (i3 x1 (op x1 x0))) = x1))
  intro ua ub
  exact (e294 ua ua).symm.trans (e294 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x0)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

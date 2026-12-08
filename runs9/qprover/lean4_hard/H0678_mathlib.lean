import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x1 x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x1 x2)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op h (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op c910 c900) (op c910 c900)) c910) c910) = (op (op (op (op c910 c901) (op c910 c900)) c910) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op c910 c901) (op c910 c900)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op c900 c911)) = (op (op c901 c910) (op c901 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) x0) x0)) (s4_6 x0 x2).symm) : (op (op (op (op x0 x1) x2) x0) x0) = (op (op (op (op x0 x1) (op x0 (i1 x2 x0))) x0) x0)).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op (op (op x0 x1) (op x0 (i1 x2 x0))) x0) x0) = x1))
    have s4_14 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_6 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) x1)).trans ((s4_10 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) x1) = x2))
    exact (((s4_14 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s4_14 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) (op (i2 x3 x1 x2) x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x0 x2)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x1) (op x0 x2)) x1 x2) x0 (e4 x1 x2 (op (op x0 x1) (op x0 x2)))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) (op c910 c911)) = (op (op c910 c901) (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_19 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) x0) x0)) (s6_8 x0 x2).symm) : (op (op (op (op x0 x1) x2) x0) x0) = (op (op (op (op x0 x1) (op x0 (i1 x2 x0))) x0) x0)).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op (op (op (op x0 x1) (op x0 (i1 x2 x0))) x0) x0) = x1))
    have s6_31 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s6_8 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) x1)).trans ((s6_19 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) x1) = x2))
    exact (((s6_31 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s6_31 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i3 x3 x1 x2)) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op x1 x2))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op x1 x2))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e12 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x0 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 x1) (op x0 x2)) x1 x2) = x0)
  have e13 : ∀ (x0 x1 x2 : M), (op (op x0 (i3 x1 x0 x2)) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e6 x0 x2 x1) : (op (op x0 (i3 x1 x0 x2)) (op x0 x2)) = x1)
  have e17 : ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) (op (i2 x3 x1 x2) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op h x2)), (e12 h x1 x2)⟩) (op (op (i2 x3 x1 x2) x1) (op (i2 x3 x1 x2) x2)) x3 (e12 (i2 x3 x1 x2) x1 x2)
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e19 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e18 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e21 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e18 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (i2 x0 x1 x2) x1) (op (i2 x0 x1 x2) x2))).trans ((e17 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) (op (i2 x0 x1 x2) x2)) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x1 (i1 x2 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 x1) h) x1 (i1 x2 x0))) (e9 x0 x2).symm) : (i2 (op (op x0 x1) x2) x1 (i1 x2 x0)) = (i2 (op (op x0 x1) (op x0 (i1 x2 x0))) x1 (i1 x2 x0))).trans ((e12 x0 x1 (i1 x2 x0)) : (i2 (op (op x0 x1) (op x0 (i1 x2 x0))) x1 (i1 x2 x0)) = x0))
  have e31 : ∀ (x0 x1 x2 : M), (d1 x0 (i3 x1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((e19 x0 (i3 x1 x0 x2) x2).symm : (d1 x0 (i3 x1 x0 x2) x2) = (op (op x0 (i3 x1 x0 x2)) (op x0 x2))).trans ((e13 x0 x1 x2) : (op (op x0 (i3 x1 x0 x2)) (op x0 x2)) = x1))
  have e32 : ∀ (x0 x2 x3 : M), (i3 (d1 x0 x3 x2) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 x0 h x2)) (fun (h : M) => ⟨(i3 h x0 x2), (e31 x0 h x2)⟩) (i3 (d1 x0 x3 x2) x0 x2) x3 (e31 x0 (d1 x0 x3 x2) x2)
  have e33 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x2) x0 x2) = x1 := fun x0 x1 x2 => ((e32 x0 x2 x1) : (i3 (d1 x0 x1 x2) x0 x2) = x1)
  have e36 : ∀ (x0 x1 x2 : M), (i3 x0 (i2 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i2 x0 x1 x2) x2)) (e21 x0 x1 x2).symm) : (i3 x0 (i2 x0 x1 x2) x2) = (i3 (d1 (i2 x0 x1 x2) x1 x2) (i2 x0 x1 x2) x2)).trans ((e33 (i2 x0 x1 x2) x1 x2) : (i3 (d1 (i2 x0 x1 x2) x1 x2) (i2 x0 x1 x2) x2) = x1))
  have e42 : ∀ (x0 x1 x2 : M), (i2 x0 x1 (i1 (i1 x0 (op x2 x1)) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 (i1 (i1 x0 (op x2 x1)) x2))) (e9 (op x2 x1) x0).symm) : (i2 x0 x1 (i1 (i1 x0 (op x2 x1)) x2)) = (i2 (op (op x2 x1) (i1 x0 (op x2 x1))) x1 (i1 (i1 x0 (op x2 x1)) x2))).trans ((e23 x2 x1 (i1 x0 (op x2 x1))) : (i2 (op (op x2 x1) (i1 x0 (op x2 x1))) x1 (i1 (i1 x0 (op x2 x1)) x2)) = x2))
  have e44 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x2) x0 (i1 x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) x2) h (i1 x2 x0))) (e23 x0 x1 x2).symm) : (i3 (op (op x0 x1) x2) x0 (i1 x2 x0)) = (i3 (op (op x0 x1) x2) (i2 (op (op x0 x1) x2) x1 (i1 x2 x0)) (i1 x2 x0))).trans ((e36 (op (op x0 x1) x2) x1 (i1 x2 x0)) : (i3 (op (op x0 x1) x2) (i2 (op (op x0 x1) x2) x1 (i1 x2 x0)) (i1 x2 x0)) = x1))
  have e58 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (i1 (i1 x0 (op x1 x2)) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 x0 h (i1 (i1 x0 (op x1 x2)) x1))) (e42 x0 x2 x1).symm) : (i3 x0 x1 (i1 (i1 x0 (op x1 x2)) x1)) = (i3 x0 (i2 x0 x2 (i1 (i1 x0 (op x1 x2)) x1)) (i1 (i1 x0 (op x1 x2)) x1))).trans ((e36 x0 x2 (i1 (i1 x0 (op x1 x2)) x1)) : (i3 x0 (i2 x0 x2 (i1 (i1 x0 (op x1 x2)) x1)) (i1 (i1 x0 (op x1 x2)) x1)) = x2))
  have e67 : ∀ (x0 x2 x3 : M), (op x0 (i3 (op x3 x2) x0 (i1 x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i3 (op h x2) x0 (i1 x2 x0))) (fun (h : M) => ⟨(op x0 h), (e44 x0 h x2)⟩) (op x0 (i3 (op x3 x2) x0 (i1 x2 x0))) x3 (e44 x0 (i3 (op x3 x2) x0 (i1 x2 x0)) x2)
  have e68 : ∀ (x0 x1 x2 : M), (op x0 (i3 (op x1 x2) x0 (i1 x2 x0))) = x1 := fun x0 x1 x2 => ((e67 x0 x2 x1) : (op x0 (i3 (op x1 x2) x0 (i1 x2 x0))) = x1)
  obtain ⟨d2, e73⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i3 (op x0 x0) x1 (i1 x0 x1)) := ⟨fun x0 x1 => (i3 (op x0 x0) x1 (i1 x0 x1)), fun x0 x1 => rfl⟩
  have e75 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e73 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (i3 (op x1 x1) x0 (i1 x1 x0)))).trans ((e68 x0 x1 x1) : (op x0 (i3 (op x1 x1) x0 (i1 x1 x0))) = x1))
  have e94 : ∀ (x0 x1 : M), (i1 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e75 x1 x0).symm) : (i1 x0 x1) = (i1 (op x1 (d2 x0 x1)) x1)).trans ((e10 x1 (d2 x0 x1)) : (i1 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e156 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (d2 (d2 x0 (op x1 x2)) x1)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i3 x0 x1 h)) (e94 (d2 x0 (op x1 x2)) x1).symm) : (i3 x0 x1 (d2 (d2 x0 (op x1 x2)) x1)) = (i3 x0 x1 (i1 (d2 x0 (op x1 x2)) x1))).trans ((congrArg (fun (h : M) => (i3 x0 x1 (i1 h x1))) (e94 x0 (op x1 x2)).symm) : (i3 x0 x1 (i1 (d2 x0 (op x1 x2)) x1)) = (i3 x0 x1 (i1 (i1 x0 (op x1 x2)) x1)))).trans ((e58 x0 x1 x2) : (i3 x0 x1 (i1 (i1 x0 (op x1 x2)) x1)) = x2))
  obtain ⟨d3, e158⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (d2 (d2 x1 (op x2 x0)) x2) := ⟨fun x0 x1 x2 => (d2 (d2 x1 (op x2 x0)) x2), fun x0 x1 x2 => rfl⟩
  have e160 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (d3 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 x0 x1 h)) (e158 x2 x0 x1)) : (i3 x0 x1 (d3 x2 x0 x1)) = (i3 x0 x1 (d2 (d2 x0 (op x1 x2)) x1))).trans ((e156 x0 x1 x2) : (i3 x0 x1 (d2 (d2 x0 (op x1 x2)) x1)) = x2))
  have e169 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d3 x1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h (d3 x1 x2 x0))) (e160 x2 x0 x1).symm) : (d1 x0 x1 (d3 x1 x2 x0)) = (d1 x0 (i3 x2 x0 (d3 x1 x2 x0)) (d3 x1 x2 x0))).trans ((e31 x0 x2 (d3 x1 x2 x0)) : (d1 x0 (i3 x2 x0 (d3 x1 x2 x0)) (d3 x1 x2 x0)) = x2))
  have e264 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x0) x0)) (e19 x0 x1 x2).symm) : (op (op (d1 x0 x1 x2) x0) x0) = (op (op (op (op x0 x1) (op x0 x2)) x0) x0)).trans ((e8 x0 x1 x2) : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x1))
  have e281 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e169 x1 x2 x0).symm) : (op (op x0 x1) x1) = (op (op (d1 x1 x2 (d3 x2 x0 x1)) x1) x1)).trans ((e264 x1 x2 (d3 x2 x0 x1)) : (op (op (d1 x1 x2 (d3 x2 x0 x1)) x1) x1) = x2))
  intro ua ub
  exact (e281 ua ua ua).symm.trans (e281 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x1 x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

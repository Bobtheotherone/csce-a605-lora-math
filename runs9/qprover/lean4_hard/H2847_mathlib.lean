import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op (op x0 x2) x2)) x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op (op x0 x2) x2)) x2)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op c900 (op (op c900 (op (op c900 c910) c910)) c910))).trans ((congrArg (fun (h : M) => (op c900 (op (op c900 (op h c910)) c910))) s2_4) : (op c900 (op (op c900 (op (op c900 c910) c910)) c910)) = (op c900 (op (op c900 (op (op c901 c910) c910)) c910)))).trans ((s2_3 c900 c901 c910) : (op c900 (op (op c900 (op (op c901 c910) c910)) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (i1 x0 (op (op x1 x2) x2)) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (op (op x1 x2) x2)) (op h x2))) (s4_6 x0 (op (op x1 x2) x2)).symm) : (op (i1 x0 (op (op x1 x2) x2)) (op x0 x2)) = (op (i1 x0 (op (op x1 x2) x2)) (op (op (i1 x0 (op (op x1 x2) x2)) (op (op x1 x2) x2)) x2))).trans ((s4_5 (i1 x0 (op (op x1 x2) x2)) x1 x2) : (op (i1 x0 (op (op x1 x2) x2)) (op (op (i1 x0 (op (op x1 x2) x2)) (op (op x1 x2) x2)) x2)) = x1))
    have s4_15 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((s4_6 (op x0 x1) (op (op x0 x1) x1)).symm : (op x0 x1) = (op (i1 (op x0 x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))).trans ((s4_10 (op x0 x1) x0 x1) : (op (i1 (op x0 x1) (op (op x0 x1) x1)) (op (op x0 x1) x1)) = x0))
    have s4_28 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((s4_15 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op x0 h)) (s4_15 x0 x0).symm) : (op x0 x0) = (op x0 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (s4_15 x0 x1).symm) : (op x0 (op x0 x0)) = (op x0 (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (op x0 h) x0))) (s4_15 x1 x0).symm) : (op x0 (op (op x0 x1) x0)) = (op x0 (op (op x0 (op x1 x0)) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (op x0 (op h x0)) x0))) (s4_15 x1 x0).symm) : (op x0 (op (op x0 (op x1 x0)) x0)) = (op x0 (op (op x0 (op (op x1 x0) x0)) x0)))).trans ((s4_5 x0 x1 x0) : (op x0 (op (op x0 (op (op x1 x0) x0)) x0)) = x1))
    exact (((s4_28 c900 c900).symm : c900 = c900).trans ((s4_28 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_17 : ∀ (x0 x1 x2 : M), (op (i1 x0 (op (op x1 x2) x2)) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (op (op x1 x2) x2)) (op h x2))) (s6_8 x0 (op (op x1 x2) x2)).symm) : (op (i1 x0 (op (op x1 x2) x2)) (op x0 x2)) = (op (i1 x0 (op (op x1 x2) x2)) (op (op (i1 x0 (op (op x1 x2) x2)) (op (op x1 x2) x2)) x2))).trans ((s6_7 (i1 x0 (op (op x1 x2) x2)) x1 x2) : (op (i1 x0 (op (op x1 x2) x2)) (op (op (i1 x0 (op (op x1 x2) x2)) (op (op x1 x2) x2)) x2)) = x1))
    have s6_25 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((s6_8 (op x0 x1) (op (op x0 x1) x1)).symm : (op x0 x1) = (op (i1 (op x0 x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))).trans ((s6_17 (op x0 x1) x0 x1) : (op (i1 (op x0 x1) (op (op x0 x1) x1)) (op (op x0 x1) x1)) = x0))
    have s6_42 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s6_25 x0 (i2 x1 x0)).symm : x0 = (op x0 (i2 x1 x0))).trans ((s6_10 x0 x1) : (op x0 (i2 x1 x0)) = x1))
    exact (((s6_42 c900 c900).symm : c900 = c900).trans ((s6_42 c900 c901) : c900 = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x0) x0) x1) x0 (e6 x1 (op (op x1 x0) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e13 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x1) x1) x0) = x1)
  have e25 : ∀ (x0 x1 : M), (i3 (op x0 (i2 x0 x1)) x1) = (i2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h (i2 x0 x1)) x1)) (e11 x1 x0).symm) : (i3 (op x0 (i2 x0 x1)) x1) = (i3 (op (op x1 (i2 x0 x1)) (i2 x0 x1)) x1)).trans ((e14 x1 (i2 x0 x1)) : (i3 (op (op x1 (i2 x0 x1)) (i2 x0 x1)) x1) = (i2 x0 x1)))
  have e35 : ∀ (x0 : M), (i2 x0 x0) = (i3 x0 x0) := fun x0 => (((e25 x0 x0).symm : (i2 x0 x0) = (i3 (op x0 (i2 x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (e11 x0 x0)) : (i3 (op x0 (i2 x0 x0)) x0) = (i3 x0 x0)))
  have e36 : ∀ (x0 : M), (op x0 (i3 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e35 x0).symm) : (op x0 (i3 x0 x0)) = (op x0 (i2 x0 x0))).trans ((e11 x0 x0) : (op x0 (i2 x0 x0)) = x0))
  have e40 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op x0 x3) x2) x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 (op (op h x2) x2)) x2), (e8 x0 h x2)⟩) (op (op x0 (op (op (op x0 x3) x2) x2)) x2) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 x0) x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) x0)) x0), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e41 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op x0 x1))).trans ((e40 x0 (op x0 x1) x1) : (op (op x0 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op x0 x1)) = x1))
  obtain ⟨d2, e47⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op x1 (op (op x0 x2) x2)) := ⟨fun x0 x1 x2 => (op x1 (op (op x0 x2) x2)), fun x0 x1 x2 => rfl⟩
  have e48 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d2 x1 x0 x2) := fun x0 x1 x2 => ((e47 x1 x0 x2).symm : (op x0 (op (op x1 x2) x2)) = (d2 x1 x0 x2))
  have e49 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x1 x0 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e47 x1 x0 x2)) : (op x0 (op (d2 x1 x0 x2) x2)) = (op x0 (op (op x0 (op (op x1 x2) x2)) x2))).trans ((e8 x0 x1 x2) : (op x0 (op (op x0 (op (op x1 x2) x2)) x2)) = x1))
  have e52 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x0 x3) x2)) x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 h) x2))) (fun (h : M) => ⟨(op (op h x2) x2), (e8 x0 h x2)⟩) (op (op (op x0 (op (op x0 x3) x2)) x2) x2) x3 (e8 x0 (op x0 (op (op x0 x3) x2)) x2)
  have e53 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x0 x1) x2)) x2) x2) = x1 := fun x0 x1 x2 => ((e52 x0 x2 x1) : (op (op (op x0 (op (op x0 x1) x2)) x2) x2) = x1)
  have e74 : ∀ (x0 x1 : M), (d1 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e9 x0 x1).symm) : (d1 x0 (i1 x0 x1)) = (d1 (op (i1 x0 x1) x1) (i1 x0 x1))).trans ((e44 (i1 x0 x1) x1) : (d1 (op (i1 x0 x1) x1) (i1 x0 x1)) = x1))
  have e76 : ∀ (x0 : M), (i3 x0 x0) = (d1 x0 x0) := fun x0 => (((e44 x0 (i3 x0 x0)).symm : (i3 x0 x0) = (d1 (op x0 (i3 x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e36 x0)) : (d1 (op x0 (i3 x0 x0)) x0) = (d1 x0 x0)))
  have e79 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) x0 x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x0 x2) x2), (e49 x0 h x2)⟩) (op (d2 (op x0 x3) x0 x2) x2) x3 (e49 x0 (op x0 x3) x2)
  have e80 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x0 x2) x2) = x1 := fun x0 x1 x2 => ((e79 x0 x2 x1) : (op (d2 (op x0 x1) x0 x2) x2) = x1)
  have e82 : ∀ (x0 x1 x2 : M), (i1 x0 (op (d2 x0 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (d2 x0 x1 x2) x2))) (e49 x1 x0 x2).symm) : (i1 x0 (op (d2 x0 x1 x2) x2)) = (i1 (op x1 (op (d2 x0 x1 x2) x2)) (op (d2 x0 x1 x2) x2))).trans ((e10 x1 (op (d2 x0 x1 x2) x2)) : (i1 (op x1 (op (d2 x0 x1 x2) x2)) (op (d2 x0 x1 x2) x2)) = x1))
  have e105 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (i3 x2 x0)) = (op x1 x2) := fun x0 x1 x2 => (((e48 x1 x0 (i3 x2 x0)).symm : (d2 x0 x1 (i3 x2 x0)) = (op x1 (op (op x0 (i3 x2 x0)) (i3 x2 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e13 x0 x2)) : (op x1 (op (op x0 (i3 x2 x0)) (i3 x2 x0))) = (op x1 x2)))
  have e120 : ∀ (x0 x1 : M), (op (d2 x0 x0 x1) x1) = (i3 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h x0 x1) x1)) (e36 x0).symm) : (op (d2 x0 x0 x1) x1) = (op (d2 (op x0 (i3 x0 x0)) x0 x1) x1)).trans ((e80 x0 (i3 x0 x0) x1) : (op (d2 (op x0 (i3 x0 x0)) x0 x1) x1) = (i3 x0 x0)))
  obtain ⟨d3, e144⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op x0 x0) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 x0) x1)), fun x0 x1 => rfl⟩
  have e145 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) x1)) = (d3 x0 x1) := fun x0 x1 => ((e144 x0 x1).symm : (op x0 (op (op x0 x0) x1)) = (d3 x0 x1))
  have e146 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e144 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op x0 (op (op x0 x0) x1)) x1) x1)).trans ((e53 x0 x0 x1) : (op (op (op x0 (op (op x0 x0) x1)) x1) x1) = x0))
  have e164 : ∀ (x0 x1 : M), (op (op (d2 x0 x0 x1) x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e48 x0 x0 x1).symm) : (op (op (d2 x0 x0 x1) x1) x1) = (op (op (op x0 (op (op x0 x1) x1)) x1) x1)).trans ((e53 x0 x1 x1) : (op (op (op x0 (op (op x0 x1) x1)) x1) x1) = x1))
  have e176 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e10 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (i1 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e146 x0 x1)) : (i1 (op (op (d3 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e177 : ∀ (x0 x1 : M), (i3 x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d3 x0 x1))) (e146 x0 x1).symm) : (i3 x0 (d3 x0 x1)) = (i3 (op (op (d3 x0 x1) x1) x1) (d3 x0 x1))).trans ((e14 (d3 x0 x1) x1) : (i3 (op (op (d3 x0 x1) x1) x1) (d3 x0 x1)) = x1))
  have e209 : ∀ (x0 : M), (d2 x0 x0 x0) = (d3 x0 x0) := fun x0 => (((e48 x0 x0 x0).symm : (d2 x0 x0 x0) = (op x0 (op (op x0 x0) x0))).trans ((e145 x0 x0) : (op x0 (op (op x0 x0) x0)) = (d3 x0 x0)))
  have e237 : ∀ (x0 : M), (op x0 (op (d3 x0 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e209 x0).symm) : (op x0 (op (d3 x0 x0) x0)) = (op x0 (op (d2 x0 x0 x0) x0))).trans ((e49 x0 x0 x0) : (op x0 (op (d2 x0 x0 x0) x0)) = x0))
  have e287 : ∀ (x0 : M), (op x0 (i1 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e176 x0 x0).symm) : (op x0 (i1 x0 x0)) = (op x0 (op (d3 x0 x0) x0))).trans ((e237 x0) : (op x0 (op (d3 x0 x0) x0)) = x0))
  have e289 : ∀ (x0 : M), (i1 x0 x0) = (d1 x0 x0) := fun x0 => (((((e14 x0 (i1 x0 x0)).symm : (i1 x0 x0) = (i3 (op (op x0 (i1 x0 x0)) (i1 x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i3 (op h (i1 x0 x0)) x0)) (e287 x0)) : (i3 (op (op x0 (i1 x0 x0)) (i1 x0 x0)) x0) = (i3 (op x0 (i1 x0 x0)) x0))).trans ((congrArg (fun (h : M) => (i3 h x0)) (e287 x0)) : (i3 (op x0 (i1 x0 x0)) x0) = (i3 x0 x0))).trans ((e76 x0) : (i3 x0 x0) = (d1 x0 x0)))
  obtain ⟨d4, e320⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (d2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e321 : ∀ (x0 x1 : M), (op (d2 x0 x1 x1) x1) = (d4 x1 x0) := fun x0 x1 => ((e320 x1 x0).symm : (op (d2 x0 x1 x1) x1) = (d4 x1 x0))
  have e322 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e320 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (op (d2 x0 x1 x1) x1))).trans ((e82 x0 x1 x1) : (i1 x0 (op (d2 x0 x1 x1) x1)) = x1))
  have e328 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e322 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (i1 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e9 x1 (d4 x0 x1)) : (op (i1 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e330 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e322 x0 x1).symm) : (d1 x0 x1) = (d1 x0 (i1 x0 (d4 x1 x0)))).trans ((e74 x0 (d4 x1 x0)) : (d1 x0 (i1 x0 (d4 x1 x0))) = (d4 x1 x0)))
  have e438 : ∀ (x0 x1 : M), (op (d2 x0 x0 x1) x1) = (d4 x0 x0) := fun x0 x1 => ((((e120 x0 x1) : (op (d2 x0 x0 x1) x1) = (i3 x0 x0)).trans ((e76 x0) : (i3 x0 x0) = (d1 x0 x0))).trans ((e330 x0 x0) : (d1 x0 x0) = (d4 x0 x0)))
  have e462 : ∀ (x0 x1 : M), (op (d4 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e438 x0 x1).symm) : (op (d4 x0 x0) x1) = (op (op (d2 x0 x0 x1) x1) x1)).trans ((e164 x0 x1) : (op (op (d2 x0 x0 x1) x1) x1) = x1))
  have e463 : ∀ (x0 x1 : M), (d4 x0 x0) = (d4 x1 x1) := fun x0 x1 => (((((e330 x0 x0).symm : (d4 x0 x0) = (d1 x0 x0)).trans ((e289 x0).symm : (d1 x0 x0) = (i1 x0 x0))).trans ((congrArg (fun (h : M) => (i1 h x0)) (e462 x1 x0).symm) : (i1 x0 x0) = (i1 (op (d4 x1 x1) x0) x0))).trans ((e10 (d4 x1 x1) x0) : (i1 (op (d4 x1 x1) x0) x0) = (d4 x1 x1)))
  have e472 : ∀ (x0 x1 : M), (d3 (d4 x0 x0) x1) = x1 := fun x0 x1 => (((((e145 (d4 x0 x0) x1).symm : (d3 (d4 x0 x0) x1) = (op (d4 x0 x0) (op (op (d4 x0 x0) (d4 x0 x0)) x1))).trans ((e462 x0 (op (op (d4 x0 x0) (d4 x0 x0)) x1)) : (op (d4 x0 x0) (op (op (d4 x0 x0) (d4 x0 x0)) x1)) = (op (op (d4 x0 x0) (d4 x0 x0)) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e462 x0 (d4 x0 x0))) : (op (op (d4 x0 x0) (d4 x0 x0)) x1) = (op (d4 x0 x0) x1))).trans ((e462 x0 x1) : (op (d4 x0 x0) x1) = x1))
  have e479 : ∀ (x0 x1 : M), (op x0 (d4 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e463 x0 x1).symm) : (op x0 (d4 x1 x1)) = (op x0 (d4 x0 x0))).trans ((e328 x0 x0) : (op x0 (d4 x0 x0)) = x0))
  have e482 : ∀ (x0 x1 : M), (i3 (d4 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (d4 x0 x0) h)) (e472 x0 x1).symm) : (i3 (d4 x0 x0) x1) = (i3 (d4 x0 x0) (d3 (d4 x0 x0) x1))).trans ((e177 (d4 x0 x0) x1) : (i3 (d4 x0 x0) (d3 (d4 x0 x0) x1)) = x1))
  have e502 : ∀ (x0 x1 : M), (d2 x0 x1 x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 x0 x1 h)) (e482 x0 x0).symm) : (d2 x0 x1 x0) = (d2 x0 x1 (i3 (d4 x0 x0) x0))).trans ((e105 x0 x1 (d4 x0 x0)) : (d2 x0 x1 (i3 (d4 x0 x0) x0)) = (op x1 (d4 x0 x0)))).trans ((e479 x1 x0) : (op x1 (d4 x0 x0)) = x1))
  have e504 : ∀ (x0 : M), (op x0 x0) = (d4 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e502 x0 x0).symm) : (op x0 x0) = (op (d2 x0 x0 x0) x0)).trans ((e321 x0 x0) : (op (d2 x0 x0 x0) x0) = (d4 x0 x0)))
  have e551 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((((congrArg (fun (h : M) => (op x0 h)) (e462 x1 x1).symm) : (op x0 x1) = (op x0 (op (d4 x1 x1) x1))).trans ((congrArg (fun (h : M) => (op x0 (op h x1))) (e504 x1).symm) : (op x0 (op (d4 x1 x1) x1)) = (op x0 (op (op x1 x1) x1)))).trans ((e48 x0 x1 x1) : (op x0 (op (op x1 x1) x1)) = (d2 x1 x0 x1))).trans ((e502 x1 x0) : (d2 x1 x0 x1) = x0))
  have e555 : ∀ (x0 x1 : M), (i1 x0 x1) = x0 := fun x0 x1 => (((e551 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (i1 x0 x1) x1)).trans ((e9 x0 x1) : (op (i1 x0 x1) x1) = x0))
  have e556 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e555 x0 (d4 x1 x0)).symm : x0 = (i1 x0 (d4 x1 x0))).trans ((e322 x0 x1) : (i1 x0 (d4 x1 x0)) = x1))
  intro ua ub
  exact (e556 ua ua).symm.trans (e556 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op (op x0 x2) x2)) x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

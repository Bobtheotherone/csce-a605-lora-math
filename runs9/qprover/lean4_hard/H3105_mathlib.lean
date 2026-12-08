import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op (op (op x0 x0) x1) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op (op (op x0 x0) x1) x0) x1)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c900 c900) c910) c900) = (op (op (op c901 c901) c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op (op (op x2 x2) x0) x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op (op (op x2 x2) x0) x2) x0)) x0) = x2)
    have s2_4 : (op (op (op c900 c900) c910) c900) = (op (op (op c901 c901) c910) c901) := (hyp : (op (op (op c900 c900) c910) c900) = (op (op (op c901 c901) c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 c900) (op (op (op (op c900 c900) c910) c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) (op h c910)) c910)) s2_4) : (op (op (op c910 c900) (op (op (op (op c900 c900) c910) c900) c910)) c910) = (op (op (op c910 c900) (op (op (op (op c901 c901) c910) c901) c910)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 c900) (op (op (op (op c901 c901) c910) c901) c910)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) (i1 x2 x1)) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x0) x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x0) x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x0) x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op x0 x0) x1) x0) x1) x0 (e2 x1 (op (op (op x0 x0) x1) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op (op (op c910 c910) c900) c910) c900) = (op (op (op (op c910 c910) c901) c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op (op (op x2 x2) x0) x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op (op (op x2 x2) x0) x2) x0)) x0) = x2)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x0) x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op (op x0 x0) x1) x0) x1) = x0)
    have s4_8 : (op (op (op (op c910 c910) c900) c910) c900) = (op (op (op (op c910 c910) c901) c910) c901) := (hyp : (op (op (op (op c910 c910) c900) c910) c900) = (op (op (op (op c910 c910) c901) c910) c901))
    have s4_9 : ∀ (x0 x1 : M), (i1 x0 (op (op (op (op x0 x0) x1) x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op (op (op x0 x0) x1) x0) x1))) (s4_5 x1 x1 x0).symm) : (i1 x0 (op (op (op (op x0 x0) x1) x0) x1)) = (i1 (op (op (op x1 x1) (op (op (op (op x0 x0) x1) x0) x1)) x1) (op (op (op (op x0 x0) x1) x0) x1))).trans ((s4_7 x1 (op (op (op (op x0 x0) x1) x0) x1)) : (i1 (op (op (op x1 x1) (op (op (op (op x0 x0) x1) x0) x1)) x1) (op (op (op (op x0 x0) x1) x0) x1)) = x1))
    have s4_42 : c900 = c901 := ((((s4_9 c910 c900).symm : c900 = (i1 c910 (op (op (op (op c910 c910) c900) c910) c900))).trans ((congrArg (fun (h : M) => (i1 c910 h)) s4_8) : (i1 c910 (op (op (op (op c910 c910) c900) c910) c900)) = (i1 c910 (op (op (op (op c910 c910) c901) c910) c901)))).trans ((s4_9 c910 c901) : (i1 c910 (op (op (op (op c910 c910) c901) c910) c901)) = c901))
    exact (s4_42 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (op (op x1 x1) (i2 x2 x1)) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x1 x1) x0) x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x1 x1) x0) x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op (op (op x1 x1) x0) x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op (op (op x1 x1) x0) x1) x0) x1) x0 (e4 x1 (op (op (op (op x1 x1) x0) x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op (op (op x2 x2) x0) x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op (op (op x2 x2) x0) x2) x0)) x0) = x2)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x0) x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op (op x0 x0) x1) x0) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op (op (op x0 x0) x1) x0) x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op (op (op (op x0 x0) x1) x0) x1) x0) = x1)
  have e11 : ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) (i1 x2 x1)) x1) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op (op h h) x1) h), (e8 h x1)⟩) (op (op (op (i1 x2 x1) (i1 x2 x1)) x1) (i1 x2 x1)) x2 (e8 (i1 x2 x1) x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) x1) x0) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op (op x0 x0) x1) x0) = (d1 x0 x1))
  have e14 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e12 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op (op x0 x0) x1) x0) x1)).trans ((e8 x0 x1) : (i1 (op (op (op x0 x0) x1) x0) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e12 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (op (i1 x0 x1) (i1 x0 x1)) x1) (i1 x0 x1))).trans ((e11 x1 x0) : (op (op (op (i1 x0 x1) (i1 x0 x1)) x1) (i1 x0 x1)) = x0))
  have e19 : ∀ (x0 x1 : M), (i2 (op (d1 x0 x1) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) x0)) (e13 x0 x1).symm) : (i2 (op (d1 x0 x1) x1) x0) = (i2 (op (op (op (op x0 x0) x1) x0) x1) x0)).trans ((e10 x0 x1) : (i2 (op (op (op (op x0 x0) x1) x0) x1) x0) = x1))
  have e20 : ∀ (x0 x2 : M), (op (d1 x0 (i2 x2 x0)) (i2 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 h x0)) (fun (h : M) => ⟨(op (d1 x0 h) h), (e19 x0 h)⟩) (op (d1 x0 (i2 x2 x0)) (i2 x2 x0)) x2 (e19 x0 (i2 x2 x0))
  have e21 : ∀ (x0 x1 : M), (op (d1 x0 (i2 x1 x0)) (i2 x1 x0)) = x1 := fun x0 x1 => ((e20 x0 x1) : (op (d1 x0 (i2 x1 x0)) (i2 x1 x0)) = x1)
  have e22 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) (i1 x0 x1))) (e15 x0 x1).symm) : (i2 (op x0 x1) (i1 x0 x1)) = (i2 (op (d1 (i1 x0 x1) x1) x1) (i1 x0 x1))).trans ((e19 (i1 x0 x1) x1) : (i2 (op (d1 (i1 x0 x1) x1) x1) (i1 x0 x1)) = x1))
  have e23 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) (i1 (op (op x0 x0) x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 (op (op x0 x0) x1) x0))) (e13 x0 x1).symm) : (i2 (d1 x0 x1) (i1 (op (op x0 x0) x1) x0)) = (i2 (op (op (op x0 x0) x1) x0) (i1 (op (op x0 x0) x1) x0))).trans ((e22 (op (op x0 x0) x1) x0) : (i2 (op (op (op x0 x0) x1) x0) (i1 (op (op x0 x0) x1) x0)) = x0))
  have e25 : ∀ (x0 : M), (i2 (d1 (op x0 x0) x0) x0) = (op x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (i2 (d1 (op x0 x0) x0) h)) (e14 x0 (op x0 x0)).symm) : (i2 (d1 (op x0 x0) x0) x0) = (i2 (d1 (op x0 x0) x0) (i1 (d1 x0 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i2 (d1 (op x0 x0) x0) (i1 h (op x0 x0)))) (e13 x0 (op x0 x0)).symm) : (i2 (d1 (op x0 x0) x0) (i1 (d1 x0 (op x0 x0)) (op x0 x0))) = (i2 (d1 (op x0 x0) x0) (i1 (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0))))).trans ((e23 (op x0 x0) x0) : (i2 (d1 (op x0 x0) x0) (i1 (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0))) = (op x0 x0)))
  have e26 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (d1 x2 x0) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op h x0)) x0)) (e13 x2 x0).symm) : (op (op (op x0 x1) (op (d1 x2 x0) x0)) x0) = (op (op (op x0 x1) (op (op (op (op x2 x2) x0) x2) x0)) x0)).trans ((e6 x0 x1 x2) : (op (op (op x0 x1) (op (op (op (op x2 x2) x0) x2) x0)) x0) = x2))
  have e27 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op (d1 (op x3 x0) x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x1) (op (d1 h x0) x0)), (e26 x0 x1 h)⟩) (op (op x0 x1) (op (d1 (op x3 x0) x0) x0)) x3 (e26 x0 x1 (op x3 x0))
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x0) (op (d1 x0 x1) x1)) := ⟨fun x0 x1 => (op (op x1 x0) (op (d1 x0 x1) x1)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e28 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 x0) (op (d1 x0 x1) x1)) x1)).trans ((e26 x1 x0 x0) : (op (op (op x1 x0) (op (d1 x0 x1) x1)) x1) = x0))
  have e31 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e28 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x0 x1)) (op (d1 (op x0 x1) x1) x1))).trans ((e27 x1 (op x0 x1) x0) : (op (op x1 (op x0 x1)) (op (d1 (op x0 x1) x1) x1)) = x0))
  have e32 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (d1 (op x2 x0) x0) x0)) = x2 := fun x0 x1 x2 => ((e27 x0 x1 x2) : (op (op x0 x1) (op (d1 (op x2 x0) x0) x0)) = x2)
  have e33 : ∀ (x0 x1 x3 : M), (op (d1 (op (op (op x0 x1) x3) x0) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) x0)) (fun (h : M) => ⟨(op (d1 h x0) x0), (e26 x0 x1 h)⟩) (op (d1 (op (op (op x0 x1) x3) x0) x0) x0) x3 (e26 x0 x1 (op (op (op x0 x1) x3) x0))
  have e34 : ∀ (x0 x1 x2 : M), (op (d1 (op (op (op x0 x1) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e33 x0 x1 x2) : (op (d1 (op (op (op x0 x1) x2) x0) x0) x0) = x2)
  have e38 : ∀ (x0 x1 : M), (d1 x0 (op (d1 x1 x0) x0)) = x1 := fun x0 x1 => (((e13 x0 (op (d1 x1 x0) x0)).symm : (d1 x0 (op (d1 x1 x0) x0)) = (op (op (op x0 x0) (op (d1 x1 x0) x0)) x0)).trans ((e26 x0 x0 x1) : (op (op (op x0 x0) (op (d1 x1 x0) x0)) x0) = x1))
  have e50 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 (d1 x0 x1) x0) := fun x0 x1 => (((e31 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d2 (op (op (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e13 x0 x1)) : (d2 (op (op (op x0 x0) x1) x0) x0) = (d2 (d1 x0 x1) x0)))
  have e88 : ∀ (x0 x1 : M), (op (d1 (d1 x0 x1) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h x0) x0)) (e13 x0 x1).symm) : (op (d1 (d1 x0 x1) x0) x0) = (op (d1 (op (op (op x0 x0) x1) x0) x0) x0)).trans ((e34 x0 x0 x1) : (op (d1 (op (op (op x0 x0) x1) x0) x0) x0) = x1))
  have e91 : ∀ (x0 x1 x2 : M), (i2 x0 (op (op (op x1 x2) x0) x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (op (op (op x1 x2) x0) x1))) (e34 x1 x2 x0).symm) : (i2 x0 (op (op (op x1 x2) x0) x1)) = (i2 (op (d1 (op (op (op x1 x2) x0) x1) x1) x1) (op (op (op x1 x2) x0) x1))).trans ((e19 (op (op (op x1 x2) x0) x1) x1) : (i2 (op (d1 (op (op (op x1 x2) x0) x1) x1) x1) (op (op (op x1 x2) x0) x1)) = x1))
  have e105 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x0 x3) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e34 x0 x3 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (d1 (op (op (op x0 x3) x2) x0) x0) x0))).trans ((e32 x0 x1 (op (op x0 x3) x2)) : (op (op x0 x1) (op (d1 (op (op (op x0 x3) x2) x0) x0) x0)) = (op (op x0 x3) x2)))
  have e132 : ∀ (x0 x1 : M), (d1 (i2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (i2 x0 x1) h)) (e21 x1 x0).symm) : (d1 (i2 x0 x1) x0) = (d1 (i2 x0 x1) (op (d1 x1 (i2 x0 x1)) (i2 x0 x1)))).trans ((e38 (i2 x0 x1) x1) : (d1 (i2 x0 x1) (op (d1 x1 (i2 x0 x1)) (i2 x0 x1))) = x1))
  have e143 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) (i2 x1 x0))) (e132 x1 x0).symm) : (i2 (op x0 x1) (i2 x1 x0)) = (i2 (op (d1 (i2 x1 x0) x1) x1) (i2 x1 x0))).trans ((e19 (i2 x1 x0) x1) : (i2 (op (d1 (i2 x1 x0) x1) x1) (i2 x1 x0)) = x1))
  have e159 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x0) = (d2 x1 x0) := fun x0 x1 => (((e31 (d1 (d1 x0 x1) x0) x0).symm : (d1 (d1 x0 x1) x0) = (d2 (op (d1 (d1 x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e88 x0 x1)) : (d2 (op (d1 (d1 x0 x1) x0) x0) x0) = (d2 x1 x0)))
  have e206 : ∀ (x0 x2 x3 : M), (op (op (op (i2 x0 x3) x2) x0) (i2 x0 x3)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(op (op (op h x2) x0) h), (e91 x0 h x2)⟩) (op (op (op (i2 x0 x3) x2) x0) (i2 x0 x3)) x3 (e91 x0 (i2 x0 x3) x2)
  obtain ⟨d3, e207⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x0 x0) x1) x0) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e208 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0 x1) := fun x0 x1 => ((((e30 (d1 x0 x1) x0).symm : (d1 x0 x1) = (op (d2 (d1 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e50 x0 x1).symm) : (op (d2 (d1 x0 x1) x0) x0) = (op (op (op x0 x0) x1) x0))).trans ((e207 x0 x1).symm : (op (op (op x0 x0) x1) x0) = (d3 x0 x1)))
  have e209 : ∀ (x0 x1 : M), (i2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e207 x1 x0)) : (i2 x0 (d3 x1 x0)) = (i2 x0 (op (op (op x1 x1) x0) x1))).trans ((e91 x0 x1 x1) : (i2 x0 (op (op (op x1 x1) x0) x1)) = x1))
  have e210 : ∀ (x0 x1 : M), (d3 (i2 x0 x1) x0) = x1 := fun x0 x1 => (((e207 (i2 x0 x1) x0) : (d3 (i2 x0 x1) x0) = (op (op (op (i2 x0 x1) (i2 x0 x1)) x0) (i2 x0 x1))).trans ((e206 x0 (i2 x0 x1) x1) : (op (op (op (i2 x0 x1) (i2 x0 x1)) x0) (i2 x0 x1)) = x1))
  have e228 : ∀ (x0 x1 : M), (d3 x0 (op x1 x0)) = (i2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x1 x0))) (e143 x1 x0).symm) : (d3 x0 (op x1 x0)) = (d3 (i2 (op x1 x0) (i2 x0 x1)) (op x1 x0))).trans ((e210 (op x1 x0) (i2 x0 x1)) : (d3 (i2 (op x1 x0) (i2 x0 x1)) (op x1 x0)) = (i2 x0 x1)))
  have e231 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x0) = (d2 x1 x0) := fun x0 x1 => ((((e208 (d3 x0 x1) x0).symm : (d3 (d3 x0 x1) x0) = (d1 (d3 x0 x1) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e208 x0 x1).symm) : (d1 (d3 x0 x1) x0) = (d1 (d1 x0 x1) x0))).trans ((e159 x0 x1) : (d1 (d1 x0 x1) x0) = (d2 x1 x0)))
  have e242 : ∀ (x0 : M), (i2 (d3 (op x0 x0) x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h x0)) (e208 (op x0 x0) x0).symm) : (i2 (d3 (op x0 x0) x0) x0) = (i2 (d1 (op x0 x0) x0) x0)).trans ((e25 x0) : (i2 (d1 (op x0 x0) x0) x0) = (op x0 x0)))
  have e248 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e31 (op x0 x1) x0).symm : (op x0 x1) = (d2 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e105 x0 x2 x0 x1).symm) : (d2 (op (op x0 x1) x0) x0) = (d2 (op (op x0 x2) x0) x0))).trans ((e31 (op x0 x2) x0) : (d2 (op (op x0 x2) x0) x0) = (op x0 x2)))
  have e259 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e248 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e30 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e260 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e248 x0 x2 x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 x2) x2)).trans ((e31 x0 x2) : (d2 (op x0 x2) x2) = x0))
  have e270 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e259 x0 x2 x1).symm) : (d2 x0 x1) = (d2 (op (d2 x0 x2) x1) x1)).trans ((e31 (d2 x0 x2) x1) : (d2 (op (d2 x0 x2) x1) x1) = (d2 x0 x2)))
  have e273 : ∀ (x0 x1 x2 : M), (i2 x0 (d2 x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((e228 x0 (d2 x1 x2)).symm : (i2 x0 (d2 x1 x2)) = (d3 x0 (op (d2 x1 x2) x0))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e259 x1 x2 x0)) : (d3 x0 (op (d2 x1 x2) x0)) = (d3 x0 x1)))
  have e316 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = x0 := fun x0 x1 => ((((((e231 x0 (d2 x0 x1)).symm : (d2 (d2 x0 x1) x0) = (d3 (d3 x0 (d2 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d3 (d3 h (d2 x0 x1)) x0)) (e259 x0 x1 (d2 x0 x1)).symm) : (d3 (d3 x0 (d2 x0 x1)) x0) = (d3 (d3 (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) x0))).trans ((e273 (d3 (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) x0 x1).symm : (d3 (d3 (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) x0) = (i2 (d3 (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1)))).trans ((e242 (d2 x0 x1)) : (i2 (d3 (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1)) = (op (d2 x0 x1) (d2 x0 x1)))).trans ((e259 x0 x1 (d2 x0 x1)) : (op (d2 x0 x1) (d2 x0 x1)) = x0))
  have e320 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e316 x0 x2).symm) : (op x0 x1) = (op (d2 (d2 x0 x2) x0) x1)).trans ((e259 (d2 x0 x2) x0 x1) : (op (d2 (d2 x0 x2) x0) x1) = (d2 x0 x2)))
  have e322 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e270 (d2 x0 x1) x0 x2).symm : (d2 (d2 x0 x1) x2) = (d2 (d2 x0 x1) x0)).trans ((e316 x0 x1) : (d2 (d2 x0 x1) x0) = x0))
  have e325 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x0) = x0 := fun x0 x1 => (((((congrArg (fun (h : M) => (d2 h x0)) (e208 x0 x1).symm) : (d2 (d3 x0 x1) x0) = (d2 (d1 x0 x1) x0)).trans ((e50 x0 x1).symm : (d2 (d1 x0 x1) x0) = (op (op x0 x0) x1))).trans ((e320 (op x0 x0) x1 x0) : (op (op x0 x0) x1) = (d2 (op x0 x0) x0))).trans ((e260 x0 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e337 : ∀ (x0 x1 : M), (d3 x0 x1) = x1 := fun x0 x1 => ((((e325 (d3 x0 x1) x0).symm : (d3 x0 x1) = (d2 (d3 (d3 x0 x1) x0) (d3 x0 x1))).trans ((congrArg (fun (h : M) => (d2 h (d3 x0 x1))) (e231 x0 x1)) : (d2 (d3 (d3 x0 x1) x0) (d3 x0 x1)) = (d2 (d2 x1 x0) (d3 x0 x1)))).trans ((e322 x1 x0 (d3 x0 x1)) : (d2 (d2 x1 x0) (d3 x0 x1)) = x1))
  have e344 : ∀ (x0 x1 : M), (i2 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e337 x1 x0).symm) : (i2 x0 x0) = (i2 x0 (d3 x1 x0))).trans ((e209 x0 x1) : (i2 x0 (d3 x1 x0)) = x1))
  intro ua ub
  exact (e344 ua ua).symm.trans (e344 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op (op (op x0 x0) x1) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

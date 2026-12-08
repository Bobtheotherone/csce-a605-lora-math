import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x1 x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x0 x2)) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 (op c910 c900)) c910) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c910 c900)) c910) h) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c910 c900)) c910) (op c910 c900)) (op c910 c910)) = (op (op (op (op c910 (op c910 c900)) c910) (op c910 c901)) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 (op c910 c900)) c910) (op c910 c901)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x0 x2)) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 x2)) (op x0 x0))) (s4_6 x0 x1).symm) : (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = (op (op (op (op x0 (op x0 (i1 x1 x0))) x0) (op x0 x2)) (op x0 x0))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op (op (op x0 (op x0 (i1 x1 x0))) x0) (op x0 x2)) (op x0 x0)) = x2))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 x2)) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) (op x1 x1))).trans ((s4_10 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) (op x1 x1)) = x2))
    have s4_22 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x1 x1)) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op x1 x1))) (s4_6 x1 x2).symm) : (op (op (op x0 x1) x2) (op x1 x1)) = (op (op (op x0 x1) (op x1 (i1 x2 x1))) (op x1 x1))).trans ((s4_15 x0 x1 (i1 x2 x1)) : (op (op (op x0 x1) (op x1 (i1 x2 x1))) (op x1 x1)) = (i1 x2 x1)))
    have s4_30 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_22 c900 c910 c900).symm : (i1 c900 c910) = (op (op (op c900 c910) c900) (op c910 c910))).trans ((congrArg (fun (h : M) => (op h (op c910 c910))) s4_8) : (op (op (op c900 c910) c900) (op c910 c910)) = (op (op (op c901 c910) c901) (op c910 c910)))).trans ((s4_22 c901 c910 c901) : (op (op (op c901 c910) c901) (op c910 c910)) = (i1 c901 c910)))
    have s4_34 : c900 = c901 := ((((s4_6 c910 c900).symm : c900 = (op c910 (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_30) : (op c910 (i1 c900 c910)) = (op c910 (i1 c901 c910)))).trans ((s4_6 c910 c901) : (op c910 (i1 c901 c910)) = c901))
    exact (s4_34 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x0 x2)) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) (i1 x0 x1))) (e7 x1 x0).symm) : (i2 (op x0 x1) (i1 x0 x1)) = (i2 (op (op x1 (i1 x0 x1)) x1) (i1 x0 x1))).trans ((e10 x1 (i1 x0 x1)) : (i2 (op (op x1 (i1 x0 x1)) x1) (i1 x0 x1)) = x1))
  have e15 : ∀ (x0 x1 : M), (i2 x0 (i1 x1 (i1 x0 x1))) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 x1 (i1 x0 x1)))) (e7 x1 x0).symm) : (i2 x0 (i1 x1 (i1 x0 x1))) = (i2 (op x1 (i1 x0 x1)) (i1 x1 (i1 x0 x1)))).trans ((e14 x1 (i1 x0 x1)) : (i2 (op x1 (i1 x0 x1)) (i1 x1 (i1 x0 x1))) = (i1 x0 x1)))
  have e18 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) x0) (op x0 (op x3 (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) x0) (op x0 h)), (e6 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) x0) (op x0 (op x3 (op x0 x0)))) x3 (e6 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e19⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e19 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x1 x0)) x1) (op x1 x0)) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) x1) (op x1 x0)) (op x1 x1)) = x0))
  have e22 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e19 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x1 (op x0 (op x1 x1)))) x1) (op x1 (op x0 (op x1 x1))))).trans ((e18 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x1 (op x0 (op x1 x1)))) x1) (op x1 (op x0 (op x1 x1)))) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) (op x0 (op x2 (op x0 x0)))) = x2 := fun x0 x1 x2 => ((e18 x0 x1 x2) : (op (op (op x0 (op x0 x1)) x0) (op x0 (op x2 (op x0 x0)))) = x2)
  have e34 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e21 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e56 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e34 x1 x2).symm) : (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = (op (d1 x0 x1) (op x1 x1))).trans ((e21 x0 x1) : (op (d1 x0 x1) (op x1 x1)) = x0))
  have e58 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e34 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e22 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e70 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e58 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e58 (d1 x3 x2) x1 x2)
  obtain ⟨d2, e71⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e73 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e71 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e58 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e74 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e71 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e70 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e78 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e73 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0 x1) x1) (op x1 x1))).trans ((e21 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e83 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (d1 x1 x2))) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (d1 x1 x2)))) (e73 x0 x2).symm) : (op x0 (i1 x1 (d1 x1 x2))) = (op (d1 (d2 x0 x2) x2) (i1 x1 (d1 x1 x2)))).trans ((e56 (d2 x0 x2) x2 x1) : (op (d1 (d2 x0 x2) x2) (i1 x1 (d1 x1 x2))) = (d2 x0 x2)))
  have e96 : ∀ (x0 x1 : M), (i2 (d2 (op (op x0 x0) x1) x0) x1) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e78 (op (op x0 x0) x1) x0).symm) : (i2 (d2 (op (op x0 x0) x1) x0) x1) = (i2 (op (op (op x0 x0) x1) (op x0 x0)) x1)).trans ((e10 (op x0 x0) x1) : (i2 (op (op (op x0 x0) x1) (op x0 x0)) x1) = (op x0 x0)))
  have e157 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) (op x0 (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) x0) (op x0 h))) (e78 x2 x0).symm) : (op (op (op x0 (op x0 x1)) x0) (op x0 (d2 x2 x0))) = (op (op (op x0 (op x0 x1)) x0) (op x0 (op x2 (op x0 x0))))).trans ((e23 x0 x1 x2) : (op (op (op x0 (op x0 x1)) x0) (op x0 (op x2 (op x0 x0)))) = x2))
  have e158 : ∀ (x0 x1 x3 : M), (op x0 (d2 (op (op (op x0 (op x0 x1)) x0) x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) x0) h)) (fun (h : M) => ⟨(op x0 (d2 h x0)), (e157 x0 x1 h)⟩) (op x0 (d2 (op (op (op x0 (op x0 x1)) x0) x3) x0)) x3 (e157 x0 x1 (op (op (op x0 (op x0 x1)) x0) x3))
  have e159 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op (op (op x0 (op x0 x1)) x0) x2) x0)) = x2 := fun x0 x1 x2 => ((e158 x0 x1 x2) : (op x0 (d2 (op (op (op x0 (op x0 x1)) x0) x2) x0)) = x2)
  have e162 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x0 (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) (op x0 (d2 x2 x0)))) (e7 x0 x1).symm) : (op (op (op x0 x1) x0) (op x0 (d2 x2 x0))) = (op (op (op x0 (op x0 (i1 x1 x0))) x0) (op x0 (d2 x2 x0)))).trans ((e157 x0 (i1 x1 x0) x2) : (op (op (op x0 (op x0 (i1 x1 x0))) x0) (op x0 (d2 x2 x0))) = x2))
  have e175 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) x0) (op x0 (d2 x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (d2 h x0))) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) x0) h), (e159 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) x0) (op x0 (d2 x3 x0))) x3 (e159 x0 x1 (op x0 (d2 x3 x0)))
  obtain ⟨d3, e176⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 (op x1 x0)) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) x1) x0), fun x0 x1 => rfl⟩
  have e178 : ∀ (x0 x1 : M), (op x0 (d2 (d3 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d2 h x0))) (e176 x1 x0)) : (op x0 (d2 (d3 x1 x0) x0)) = (op x0 (d2 (op (op (op x0 (op x0 x1)) x0) x1) x0))).trans ((e159 x0 x1 x1) : (op x0 (d2 (op (op (op x0 (op x0 x1)) x0) x1) x0)) = x1))
  have e179 : ∀ (x0 x1 : M), (d3 (op x0 (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((e176 (op x0 (d2 x1 x0)) x0) : (d3 (op x0 (d2 x1 x0)) x0) = (op (op (op x0 (op x0 (op x0 (d2 x1 x0)))) x0) (op x0 (d2 x1 x0)))).trans ((e175 x0 (op x0 (d2 x1 x0)) x1) : (op (op (op x0 (op x0 (op x0 (d2 x1 x0)))) x0) (op x0 (d2 x1 x0))) = x1))
  have e201 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e8 x1 (d2 (d3 x0 x1) x1)).symm : (d2 (d3 x0 x1) x1) = (i1 (op x1 (d2 (d3 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e178 x1 x0)) : (i1 (op x1 (d2 (d3 x0 x1) x1)) x1) = (i1 x0 x1)))
  have e208 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h) x0)) (e74 x1 x0).symm) : (d3 (op x0 x1) x0) = (d3 (op x0 (d2 (d1 x1 x0) x0)) x0)).trans ((e179 x0 (d1 x1 x0)) : (d3 (op x0 (d2 (d1 x1 x0) x0)) x0) = (d1 x1 x0)))
  have e467 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x1 (d2 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 (d2 x2 x1)))) (e7 x1 x0).symm) : (op (op x0 x1) (op x1 (d2 x2 x1))) = (op (op (op x1 (i1 x0 x1)) x1) (op x1 (d2 x2 x1)))).trans ((e162 x1 (i1 x0 x1) x2) : (op (op (op x1 (i1 x0 x1)) x1) (op x1 (d2 x2 x1))) = x2))
  have e469 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (i2 x1 x0) := fun x0 x1 => (((e10 (op x0 (d2 x1 x0)) x0).symm : (op x0 (d2 x1 x0)) = (i2 (op (op (op x0 (d2 x1 x0)) x0) (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e162 x0 (d2 x1 x0) x1)) : (i2 (op (op (op x0 (d2 x1 x0)) x0) (op x0 (d2 x1 x0))) x0) = (i2 x1 x0)))
  have e507 : ∀ (x0 x1 : M), (i2 (d3 x0 x1) x1) = x0 := fun x0 x1 => ((((e469 x1 (d3 x0 x1)).symm : (i2 (d3 x0 x1) x1) = (op x1 (d2 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e201 x0 x1)) : (op x1 (d2 (d3 x0 x1) x1)) = (op x1 (i1 x0 x1)))).trans ((e7 x1 x0) : (op x1 (i1 x0 x1)) = x0))
  have e508 : ∀ (x0 x1 : M), (d3 (i2 x0 x1) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x1)) (e469 x1 x0).symm) : (d3 (i2 x0 x1) x1) = (d3 (op x1 (d2 x0 x1)) x1)).trans ((e208 x1 (d2 x0 x1)) : (d3 (op x1 (d2 x0 x1)) x1) = (d1 (d2 x0 x1) x1))).trans ((e73 x0 x1) : (d1 (d2 x0 x1) x1) = x0))
  have e517 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d3 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e507 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (i2 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (i2 (d3 x0 x1) x1))) (e507 x0 x1).symm) : (op (op x0 x1) (i2 (d3 x0 x1) x1)) = (op (op (i2 (d3 x0 x1) x1) x1) (i2 (d3 x0 x1) x1)))).trans ((e9 (d3 x0 x1) x1) : (op (op (i2 (d3 x0 x1) x1) x1) (i2 (d3 x0 x1) x1)) = (d3 x0 x1)))
  have e558 : ∀ (x0 : M), (i2 (i1 x0 x0) x0) = (op x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (i2 h x0)) (e201 x0 x0).symm) : (i2 (i1 x0 x0) x0) = (i2 (d2 (d3 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 (d2 h x0) x0)) (e517 x0 x0).symm) : (i2 (d2 (d3 x0 x0) x0) x0) = (i2 (d2 (op (op x0 x0) x0) x0) x0))).trans ((e96 x0 x0) : (i2 (d2 (op (op x0 x0) x0) x0) x0) = (op x0 x0)))
  have e618 : ∀ (x0 : M), (i1 x0 x0) = (d1 x0 x0) := fun x0 => ((((e508 (i1 x0 x0) x0).symm : (i1 x0 x0) = (d3 (i2 (i1 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e558 x0)) : (d3 (i2 (i1 x0 x0) x0) x0) = (d3 (op x0 x0) x0))).trans ((e208 x0 x0) : (d3 (op x0 x0) x0) = (d1 x0 x0)))
  have e623 : ∀ (x0 : M), (i2 x0 (op x0 x0)) = (d1 x0 x0) := fun x0 => (((((congrArg (fun (h : M) => (i2 x0 h)) (e34 x0 x0)) : (i2 x0 (op x0 x0)) = (i2 x0 (i1 x0 (d1 x0 x0)))).trans ((congrArg (fun (h : M) => (i2 x0 (i1 x0 h))) (e618 x0).symm) : (i2 x0 (i1 x0 (d1 x0 x0))) = (i2 x0 (i1 x0 (i1 x0 x0))))).trans ((e15 x0 x0) : (i2 x0 (i1 x0 (i1 x0 x0))) = (i1 x0 x0))).trans ((e618 x0) : (i1 x0 x0) = (d1 x0 x0)))
  have e847 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i2 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e469 x1 x2).symm) : (op (op x0 x1) (i2 x2 x1)) = (op (op x0 x1) (op x1 (d2 x2 x1)))).trans ((e467 x0 x1 x2) : (op (op x0 x1) (op x1 (d2 x2 x1))) = x2))
  have e878 : ∀ (x0 x1 : M), (op (d2 x0 x1) (d1 x1 x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (d1 x1 x1))) (e78 x0 x1).symm) : (op (d2 x0 x1) (d1 x1 x1)) = (op (op x0 (op x1 x1)) (d1 x1 x1))).trans ((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) h)) (e623 x1).symm) : (op (op x0 (op x1 x1)) (d1 x1 x1)) = (op (op x0 (op x1 x1)) (i2 x1 (op x1 x1))))).trans ((e847 x0 (op x1 x1) x1) : (op (op x0 (op x1 x1)) (i2 x1 (op x1 x1))) = x1))
  have e1024 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1 x1))) (e74 x0 x1).symm) : (op x0 (d1 x1 x1)) = (op (d2 (d1 x0 x1) x1) (d1 x1 x1))).trans ((e878 (d1 x0 x1) x1) : (op (d2 (d1 x0 x1) x1) (d1 x1 x1)) = x1))
  have e1032 : ∀ (x0 x1 : M), (d1 x0 x0) = (i1 x0 x1) := fun x0 x1 => (((e8 x1 (d1 x0 x0)).symm : (d1 x0 x0) = (i1 (op x1 (d1 x0 x0)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e1024 x1 x0)) : (i1 (op x1 (d1 x0 x0)) x1) = (i1 x0 x1)))
  have e1089 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => ((((e83 x0 x2 x1).symm : (d2 x0 x1) = (op x0 (i1 x2 (d1 x2 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e1032 x2 (d1 x2 x1)).symm) : (op x0 (i1 x2 (d1 x2 x1))) = (op x0 (d1 x2 x2)))).trans ((e1024 x0 x2) : (op x0 (d1 x2 x2)) = x2))
  intro ua ub
  exact (e1089 ua ua ua).symm.trans (e1089 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

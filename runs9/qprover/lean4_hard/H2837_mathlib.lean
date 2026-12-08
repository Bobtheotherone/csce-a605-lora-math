import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op x1 x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) c910) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) c910) h) (op c910 c910))) s2_4) : (op (op (op (op c910 c900) c910) (op c910 c900)) (op c910 c910)) = (op (op (op (op c910 c900) c910) (op c910 c901)) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c900) c910) (op c910 c901)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 x2)) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) (op x1 x1))).trans ((s4_5 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) (op x1 x1)) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x1 x1)) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op x1 x1))) (s4_6 x1 x2).symm) : (op (op (op x0 x1) x2) (op x1 x1)) = (op (op (op x0 x1) (op x1 (i1 x2 x1))) (op x1 x1))).trans ((s4_10 x0 x1 (i1 x2 x1)) : (op (op (op x0 x1) (op x1 (i1 x2 x1))) (op x1 x1)) = (i1 x2 x1)))
    have s4_25 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_17 c900 c910 c900).symm : (i1 c900 c910) = (op (op (op c900 c910) c900) (op c910 c910))).trans ((congrArg (fun (h : M) => (op h (op c910 c910))) s4_8) : (op (op (op c900 c910) c900) (op c910 c910)) = (op (op (op c901 c910) c901) (op c910 c910)))).trans ((s4_17 c901 c910 c901) : (op (op (op c901 c910) c901) (op c910 c910)) = (i1 c901 c910)))
    have s4_29 : c900 = c901 := ((((s4_6 c910 c900).symm : c900 = (op c910 (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_25) : (op c910 (i1 c900 c910)) = (op c910 (i1 c901 c910)))).trans ((s4_6 c910 c901) : (op c910 (i1 c901 c910)) = c901))
    exact (s4_29 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) (i1 x0 x1))) (e7 x1 x0).symm) : (i2 (op x0 x1) (i1 x0 x1)) = (i2 (op (op x1 (i1 x0 x1)) x1) (i1 x0 x1))).trans ((e10 x1 (i1 x0 x1)) : (i2 (op (op x1 (i1 x0 x1)) x1) (i1 x0 x1)) = x1))
  have e15 : ∀ (x0 x1 : M), (i2 x0 (i1 x1 (i1 x0 x1))) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 x1 (i1 x0 x1)))) (e7 x1 x0).symm) : (i2 x0 (i1 x1 (i1 x0 x1))) = (i2 (op x1 (i1 x0 x1)) (i1 x1 (i1 x0 x1)))).trans ((e14 x1 (i1 x0 x1)) : (i2 (op x1 (i1 x0 x1)) (i1 x1 (i1 x0 x1))) = (i1 x0 x1)))
  have e18 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (op x0 (op x3 (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op x0 h)), (e6 x0 x1 h)⟩) (op (op (op x0 x1) x0) (op x0 (op x3 (op x0 x0)))) x3 (e6 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e19⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x0) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) (op x0 x1)) = (d1 x1 x0) := fun x0 x1 => ((e19 x1 x0).symm : (op (op (op x0 x1) x0) (op x0 x1)) = (d1 x1 x0))
  have e21 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e19 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 x0) x1) (op x1 x0)) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op x1 x0) x1) (op x1 x0)) (op x1 x1)) = x0))
  have e22 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e19 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x0 (op x1 x1))) x1) (op x1 (op x0 (op x1 x1))))).trans ((e18 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x0 (op x1 x1))) x1) (op x1 (op x0 (op x1 x1)))) = x0))
  have e26 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 x2)) (op x1 x1))) (e7 x1 x0).symm) : (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) (op x1 x1))).trans ((e6 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) (op x1 x1)) = x2))
  have e35 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e21 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e42 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (i1 x0 x1) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e7 x1 x0).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (op x1 (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (op (op h x1) (op x1 (i1 x0 x1)))) (e7 x1 x0).symm) : (op (op x0 x1) (op x1 (i1 x0 x1))) = (op (op (op x1 (i1 x0 x1)) x1) (op x1 (i1 x0 x1))))).trans ((e20 x1 (i1 x0 x1)) : (op (op (op x1 (i1 x0 x1)) x1) (op x1 (i1 x0 x1))) = (d1 (i1 x0 x1) x1)))
  have e44 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e20 x1 x0).symm) : (i2 (d1 x0 x1) x1) = (i2 (op (op (op x1 x0) x1) (op x1 x0)) x1)).trans ((e10 (op x1 x0) x1) : (i2 (op (op (op x1 x0) x1) (op x1 x0)) x1) = (op x1 x0)))
  have e53 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 (d1 x0 x0) x0) := fun x0 => (((e22 (op (op x0 x0) x0) x0).symm : (op (op x0 x0) x0) = (d1 (op (op (op x0 x0) x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e20 x0 x0)) : (d1 (op (op (op x0 x0) x0) (op x0 x0)) x0) = (d1 (d1 x0 x0) x0)))
  have e63 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e35 x1 x2).symm) : (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = (op (d1 x0 x1) (op x1 x1))).trans ((e21 x0 x1) : (op (d1 x0 x1) (op x1 x1)) = x0))
  have e65 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e35 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e22 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e135 : ∀ (x0 : M), (d1 (i1 x0 x0) x0) = (d1 (d1 x0 x0) x0) := fun x0 => (((e42 x0 x0).symm : (d1 (i1 x0 x0) x0) = (op (op x0 x0) x0)).trans ((e53 x0) : (op (op x0 x0) x0) = (d1 (d1 x0 x0) x0)))
  have e136 : ∀ (x0 : M), (i1 x0 x0) = (d1 x0 x0) := fun x0 => ((((e21 (i1 x0 x0) x0).symm : (i1 x0 x0) = (op (d1 (i1 x0 x0) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e135 x0)) : (op (d1 (i1 x0 x0) x0) (op x0 x0)) = (op (d1 (d1 x0 x0) x0) (op x0 x0)))).trans ((e21 (d1 x0 x0) x0) : (op (d1 (d1 x0 x0) x0) (op x0 x0)) = (d1 x0 x0)))
  have e141 : ∀ (x0 : M), (i2 x0 (op x0 x0)) = (d1 x0 x0) := fun x0 => (((((congrArg (fun (h : M) => (i2 x0 h)) (e35 x0 x0)) : (i2 x0 (op x0 x0)) = (i2 x0 (i1 x0 (d1 x0 x0)))).trans ((congrArg (fun (h : M) => (i2 x0 (i1 x0 h))) (e136 x0).symm) : (i2 x0 (i1 x0 (d1 x0 x0))) = (i2 x0 (i1 x0 (i1 x0 x0))))).trans ((e15 x0 x0) : (i2 x0 (i1 x0 (i1 x0 x0))) = (i1 x0 x0))).trans ((e136 x0) : (i1 x0 x0) = (d1 x0 x0)))
  obtain ⟨d2, e168⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e170 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e168 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e65 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e179 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e170 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0 x1) x1) (op x1 x1))).trans ((e21 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e181 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (i2 x1 x0) := fun x0 x1 => (((e44 (d2 x1 x0) x0).symm : (op x0 (d2 x1 x0)) = (i2 (d1 (d2 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e170 x1 x0)) : (i2 (d1 (d2 x1 x0) x0) x0) = (i2 x1 x0)))
  have e184 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (d1 x1 x2))) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (d1 x1 x2)))) (e170 x0 x2).symm) : (op x0 (i1 x1 (d1 x1 x2))) = (op (d1 (d2 x0 x2) x2) (i1 x1 (d1 x1 x2)))).trans ((e63 (d2 x0 x2) x2 x1) : (op (d1 (d2 x0 x2) x2) (i1 x1 (d1 x1 x2))) = (d2 x0 x2)))
  have e205 : ∀ (x0 x1 : M), (i2 (op (d2 x0 x1) x0) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x0) (op x1 x1))) (e179 x0 x1).symm) : (i2 (op (d2 x0 x1) x0) (op x1 x1)) = (i2 (op (op x0 (op x1 x1)) x0) (op x1 x1))).trans ((e10 x0 (op x1 x1)) : (i2 (op (op x0 (op x1 x1)) x0) (op x1 x1)) = x0))
  have e343 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((e179 (op (op x0 x1) (op x1 x2)) x1).symm : (d2 (op (op x0 x1) (op x1 x2)) x1) = (op (op (op x0 x1) (op x1 x2)) (op x1 x1))).trans ((e26 x0 x1 x2) : (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = x2))
  have e344 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op x1 (d2 x3 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op (op x0 x1) (op x1 h)), (e343 x0 x1 h)⟩) (op (op x0 x1) (op x1 (d2 x3 x1))) x3 (e343 x0 x1 (d2 x3 x1))
  obtain ⟨d3, e345⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e346 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x0)) = (d3 x0 x1) := fun x0 x1 => ((e345 x0 x1).symm : (op (op x0 x1) (op x1 x0)) = (d3 x0 x1))
  have e347 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e345 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x0)) x1)).trans ((e343 x0 x1 x0) : (d2 (op (op x0 x1) (op x1 x0)) x1) = x0))
  have e348 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e345 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op (d2 x0 x1) x1) (op x1 (d2 x0 x1)))).trans ((e344 (d2 x0 x1) x1 x0) : (op (op (d2 x0 x1) x1) (op x1 (d2 x0 x1))) = x0))
  have e349 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i2 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e181 x1 x2).symm) : (op (op x0 x1) (i2 x2 x1)) = (op (op x0 x1) (op x1 (d2 x2 x1)))).trans ((e344 x0 x1 x2) : (op (op x0 x1) (op x1 (d2 x2 x1))) = x2))
  have e360 : ∀ (x0 x1 : M), (d2 (d2 (op x0 x1) x1) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e184 (op x0 x1) x0 x1).symm) : (d2 (d2 (op x0 x1) x1) x1) = (d2 (op (op x0 x1) (i1 x0 (d1 x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d2 (op (op x0 x1) h) x1)) (e35 x1 x0).symm) : (d2 (op (op x0 x1) (i1 x0 (d1 x0 x1))) x1) = (d2 (op (op x0 x1) (op x1 x1)) x1))).trans ((e343 x0 x1 x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = x1))
  have e377 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e347 x0 x1).symm) : (d1 x0 x1) = (d1 (d2 (d3 x0 x1) x1) x1)).trans ((e170 (d3 x0 x1) x1) : (d1 (d2 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e378 : ∀ (x0 x1 : M), (i2 (d3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e181 x1 (d3 x0 x1)).symm : (i2 (d3 x0 x1) x1) = (op x1 (d2 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e347 x0 x1)) : (op x1 (d2 (d3 x0 x1) x1)) = (op x1 x0)))
  have e398 : ∀ (x0 : M), (d2 (op x0 x0) x0) = (d3 x0 x0) := fun x0 => ((((e184 (op x0 x0) x0 x0).symm : (d2 (op x0 x0) x0) = (op (op x0 x0) (i1 x0 (d1 x0 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (e35 x0 x0).symm) : (op (op x0 x0) (i1 x0 (d1 x0 x0))) = (op (op x0 x0) (op x0 x0)))).trans ((e346 x0 x0) : (op (op x0 x0) (op x0 x0)) = (d3 x0 x0)))
  have e525 : ∀ (x0 : M), (op x0 x0) = (d3 x0 x0) := fun x0 => (((((((e205 (op x0 x0) x0).symm : (op x0 x0) = (i2 (op (d2 (op x0 x0) x0) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (i2 (op h (op x0 x0)) (op x0 x0))) (e398 x0)) : (i2 (op (d2 (op x0 x0) x0) (op x0 x0)) (op x0 x0)) = (i2 (op (d3 x0 x0) (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i2 h (op x0 x0))) (e179 (d3 x0 x0) x0)) : (i2 (op (d3 x0 x0) (op x0 x0)) (op x0 x0)) = (i2 (d2 (d3 x0 x0) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i2 h (op x0 x0))) (e347 x0 x0)) : (i2 (d2 (d3 x0 x0) x0) (op x0 x0)) = (i2 x0 (op x0 x0)))).trans ((e141 x0) : (i2 x0 (op x0 x0)) = (d1 x0 x0))).trans ((e377 x0 x0) : (d1 x0 x0) = (d3 x0 x0)))
  have e543 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d2 h x0)) (e347 x0 x0).symm) : (d2 x0 x0) = (d2 (d2 (d3 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 (d2 h x0) x0)) (e525 x0).symm) : (d2 (d2 (d3 x0 x0) x0) x0) = (d2 (d2 (op x0 x0) x0) x0))).trans ((e360 x0 x0) : (d2 (d2 (op x0 x0) x0) x0) = x0))
  have e547 : ∀ (x0 : M), (d3 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e543 x0).symm) : (d3 x0 x0) = (d3 (d2 x0 x0) x0)).trans ((e348 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e548 : ∀ (x0 : M), (i2 x0 x0) = x0 := fun x0 => (((((congrArg (fun (h : M) => (i2 h x0)) (e547 x0).symm) : (i2 x0 x0) = (i2 (d3 x0 x0) x0)).trans ((e378 x0 x0) : (i2 (d3 x0 x0) x0) = (op x0 x0))).trans ((e525 x0) : (op x0 x0) = (d3 x0 x0))).trans ((e547 x0) : (d3 x0 x0) = x0))
  have e549 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e548 x1).symm) : (op (op x0 x1) x1) = (op (op x0 x1) (i2 x1 x1))).trans ((e349 x0 x1 x1) : (op (op x0 x1) (i2 x1 x1)) = x1))
  have e605 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e547 x1).symm) : (op x0 x1) = (op x0 (d3 x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e525 x1).symm) : (op x0 (d3 x1 x1)) = (op x0 (op x1 x1)))).trans ((e179 x0 x1) : (op x0 (op x1 x1)) = (d2 x0 x1)))
  have e606 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = x1 := fun x0 x1 => ((((e605 (d2 x0 x1) x1).symm : (d2 (d2 x0 x1) x1) = (op (d2 x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e605 x0 x1).symm) : (op (d2 x0 x1) x1) = (op (op x0 x1) x1))).trans ((e549 x0 x1) : (op (op x0 x1) x1) = x1))
  have e607 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e347 x0 x1).symm) : (d2 x0 x1) = (d2 (d2 (d3 x0 x1) x1) x1)).trans ((e606 (d3 x0 x1) x1) : (d2 (d2 (d3 x0 x1) x1) x1) = x1))
  have e608 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e607 (d3 x1 x0) x0).symm : x0 = (d2 (d3 x1 x0) x0)).trans ((e347 x1 x0) : (d2 (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e608 ua ua).symm.trans (e608 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

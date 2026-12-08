import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x1) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x1) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c900 c910) c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op h (op (op c900 c910) c910))))) s2_4) : (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c900 c910) c910)))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c910) c910)))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c910) c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) (op h x0))))) (s4_6 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) h)))) (s4_6 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s4_11 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s4_23 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (s4_16 x0 x1 x0).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 (op (op x1 x0) x0)))))).trans ((s4_16 x0 x0 (op x0 (op (op x1 x0) x0))) : (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 (op (op x1 x0) x0))))) = x0))
    have s4_29 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_23 x0 (op (op x1 x0) x0)).symm : x0 = (op (op x0 x0) (op x0 (op (op x1 x0) x0)))).trans ((s4_16 x0 x1 x0) : (op (op x0 x0) (op x0 (op (op x1 x0) x0))) = x1))
    exact (((s4_29 c900 c900).symm : c900 = c900).trans ((s4_29 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_18 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) (op h x0))))) (s6_8 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))))).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))) = x1))
    have s6_27 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) h)))) (s6_8 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s6_18 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s6_35 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (s6_10 (op x2 x0) x1).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))).trans ((s6_27 x0 x2 (i2 x1 (op x2 x0))) : (op (op x0 x0) (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))) = x2))
    exact (((s6_35 c900 c900 c900).symm : c900 = (op (op c900 c900) (op c900 c900))).trans ((s6_35 c900 c900 c901) : (op (op c900 c900) (op c900 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x0) x0) x1) x0 (e6 x1 (op (op x1 x0) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e13 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) (i3 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x1) x1) x0) = x1)
  have e24 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) (i1 x0 x1))) (e9 x0 x1).symm) : (i3 (op x0 x1) (i1 x0 x1)) = (i3 (op (op (i1 x0 x1) x1) x1) (i1 x0 x1))).trans ((e14 (i1 x0 x1) x1) : (i3 (op (op (i1 x0 x1) x1) x1) (i1 x0 x1)) = x1))
  have e40 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x0 x0) x3) x0) (op (op x2 x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (op (op x2 x0) x0))), (e8 x0 h x2)⟩) (op x0 (op (op (op (op x0 x0) x3) x0) (op (op x2 x0) x0))) x3 (e8 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op (op x0 x1) x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op (op x0 x1) x1))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e41 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x1 x0) x0))))).trans ((e8 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x1 x0) x0)))) = x1))
  have e44 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e41 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op x0 (op (op (op (op x0 x0) x1) x0) (op (op (op (op x0 x0) x1) x0) x0)))).trans ((e40 x0 (op (op x0 x0) x1) x1) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op (op (op x0 x0) x1) x0) x0))) = x1))
  have e45 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e40 x0 x2 x1) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x2 x0) x0))) = x1)
  have e46 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) (op x0 x3)) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(op (op h x0) (op (op x2 x0) x0)), (e8 x0 h x2)⟩) (op (op (op (op x0 x0) (op x0 x3)) x0) (op (op x2 x0) x0)) x3 (e8 x0 (op (op x0 x0) (op x0 x3)) x2)
  obtain ⟨d2, e47⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x0 x1) x1)) = (d2 x0 x1) := fun x0 x1 => ((e47 x0 x1).symm : (op (op x0 x1) (op (op x0 x1) x1)) = (d2 x0 x1))
  have e50 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((e47 (op (op x0 x0) (op x0 x1)) x0) : (d2 (op (op x0 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) (op x0 x1)) x0) (op (op (op (op x0 x0) (op x0 x1)) x0) x0))).trans ((e46 x0 (op (op x0 x0) (op x0 x1)) x1) : (op (op (op (op x0 x0) (op x0 x1)) x0) (op (op (op (op x0 x0) (op x0 x1)) x0) x0)) = x1))
  have e69 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e10 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e43 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  obtain ⟨d3, e90⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e91 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e90 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d3 x1 x0))
  have e92 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e90 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e50 x1 x0) : (d2 (op (op x1 x1) (op x1 x0)) x1) = x0))
  have e107 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 (i2 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e11 x0 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op x0 (i2 x1 x0)))).trans ((e91 x0 (i2 x1 x0)) : (op (op x0 x0) (op x0 (i2 x1 x0))) = (d3 (i2 x1 x0) x0)))
  have e116 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e91 x1 x0).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x1 x1) (op x1 x0)) x1)).trans ((e44 x1 (op x1 x0)) : (d1 (op (op x1 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e151 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e69 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e44 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  have e263 : ∀ (x0 x1 x3 : M), (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (i1 x0 (d1 x0 x1)) h), (e151 x0 x1 h)⟩) (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) x3 (e151 x0 x1 (d1 x3 x1))
  obtain ⟨d4, e264⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e265 : ∀ (x0 x1 : M), (op (i1 x0 (d1 x0 x1)) x0) = (d4 x0 x1) := fun x0 x1 => ((e264 x0 x1).symm : (op (i1 x0 (d1 x0 x1)) x0) = (d4 x0 x1))
  have e267 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e264 (d1 x0 x1) x1) : (d4 (d1 x0 x1) x1) = (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1))).trans ((e263 (d1 x0 x1) x1 x0) : (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1)) = x0))
  have e289 : ∀ (x0 x1 : M), (d4 (op x0 x1) x0) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e116 x1 x0).symm) : (d4 (op x0 x1) x0) = (d4 (d1 (d3 x1 x0) x0) x0)).trans ((e267 (d3 x1 x0) x0) : (d4 (d1 (d3 x1 x0) x0) x0) = (d3 x1 x0)))
  have e296 : ∀ (x0 x1 : M), (d3 (i2 x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => ((((e107 x1 x0).symm : (d3 (i2 x0 x1) x1) = (op (op x1 x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e69 x1 x0)) : (op (op x1 x1) x0) = (op (i1 x0 (d1 x0 x1)) x0))).trans ((e265 x0 x1) : (op (i1 x0 (d1 x0 x1)) x0) = (d4 x0 x1)))
  have e556 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d4 x1 x0) x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (op h x0) (op (op x2 x0) x0)))) (e296 x1 x0).symm) : (op x0 (op (op (d4 x1 x0) x0) (op (op x2 x0) x0))) = (op x0 (op (op (d3 (i2 x1 x0) x0) x0) (op (op x2 x0) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (op h x0) (op (op x2 x0) x0)))) (e107 x0 x1).symm) : (op x0 (op (op (d3 (i2 x1 x0) x0) x0) (op (op x2 x0) x0))) = (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x2 x0) x0))))).trans ((e45 x0 x1 x2) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x2 x0) x0))) = x1))
  have e557 : ∀ (x0 x2 x3 : M), (op (op (d4 (op x0 x3) x0) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (d4 h x0) x0) (op (op x2 x0) x0)), (e556 x0 h x2)⟩) (op (op (d4 (op x0 x3) x0) x0) (op (op x2 x0) x0)) x3 (e556 x0 (op x0 x3) x2)
  obtain ⟨d5, e558⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e560 : ∀ (x0 x1 : M), (op x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e558 x1 x0)) : (op x0 (d5 x1 x0)) = (op x0 (op (op (d4 x1 x0) x0) (op (op x1 x0) x0)))).trans ((e556 x0 x1 x1) : (op x0 (op (op (d4 x1 x0) x0) (op (op x1 x0) x0))) = x1))
  have e561 : ∀ (x0 x1 : M), (d5 (op x0 x1) x0) = x1 := fun x0 x1 => (((e558 (op x0 x1) x0) : (d5 (op x0 x1) x0) = (op (op (d4 (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))).trans ((e557 x0 (op x0 x1) x1) : (op (op (d4 (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) = x1))
  have e563 : ∀ (x0 x2 x3 : M), (op (d4 (op x0 (op x3 (op (op x2 x0) x0))) x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (fun (h : M) => ⟨(op (d4 h x0) x0), (e556 x0 h x2)⟩) (op (d4 (op x0 (op x3 (op (op x2 x0) x0))) x0) x0) x3 (e556 x0 (op x0 (op x3 (op (op x2 x0) x0))) x2)
  have e564 : ∀ (x0 x1 x2 : M), (op (d3 (op x0 (op (op x1 x2) x2)) x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e289 x2 (op x0 (op (op x1 x2) x2))).symm) : (op (d3 (op x0 (op (op x1 x2) x2)) x2) x2) = (op (d4 (op x2 (op x0 (op (op x1 x2) x2))) x2) x2)).trans ((e563 x2 x1 x0) : (op (d4 (op x2 (op x0 (op (op x1 x2) x2))) x2) x2) = x0))
  obtain ⟨d6, e702⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op x0 (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e703 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x1)) = (d6 x0 x1) := fun x0 x1 => ((e702 x0 x1).symm : (op x0 (op (op x0 x1) x1)) = (d6 x0 x1))
  have e704 : ∀ (x0 x1 : M), (op (d3 (d6 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 h x1) x1)) (e702 x0 x1)) : (op (d3 (d6 x0 x1) x1) x1) = (op (d3 (op x0 (op (op x0 x1) x1)) x1) x1)).trans ((e564 x0 x0 x1) : (op (d3 (op x0 (op (op x0 x1) x1)) x1) x1) = x0))
  have e744 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d6 x0 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op x0 (op h x1))) (e704 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op (op (d3 (d6 x0 x1) x1) x1) x1))).trans ((congrArg (fun (h : M) => (op h (op (op (d3 (d6 x0 x1) x1) x1) x1))) (e704 x0 x1).symm) : (op x0 (op (op (d3 (d6 x0 x1) x1) x1) x1)) = (op (op (d3 (d6 x0 x1) x1) x1) (op (op (d3 (d6 x0 x1) x1) x1) x1)))).trans ((e48 (d3 (d6 x0 x1) x1) x1) : (op (op (d3 (d6 x0 x1) x1) x1) (op (op (d3 (d6 x0 x1) x1) x1) x1)) = (d2 (d3 (d6 x0 x1) x1) x1))).trans ((e92 (d6 x0 x1) x1) : (d2 (d3 (d6 x0 x1) x1) x1) = (d6 x0 x1)))
  have e763 : ∀ (x0 x1 : M), (d6 x0 (i3 x1 x0)) = (op x0 x1) := fun x0 x1 => (((e703 x0 (i3 x1 x0)).symm : (d6 x0 (i3 x1 x0)) = (op x0 (op (op x0 (i3 x1 x0)) (i3 x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e13 x0 x1)) : (op x0 (op (op x0 (i3 x1 x0)) (i3 x1 x0))) = (op x0 x1)))
  have e890 : ∀ (x0 x1 : M), (d5 (d6 x0 x1) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x0)) (e744 x0 x1).symm) : (d5 (d6 x0 x1) x0) = (d5 (op x0 (op x0 x1)) x0)).trans ((e561 x0 (op x0 x1)) : (d5 (op x0 (op x0 x1)) x0) = (op x0 x1)))
  have e976 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((((e890 x0 (i3 x1 x0)).symm : (op x0 (i3 x1 x0)) = (d5 (d6 x0 (i3 x1 x0)) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e763 x0 x1)) : (d5 (d6 x0 (i3 x1 x0)) x0) = (d5 (op x0 x1) x0))).trans ((e561 x0 x1) : (d5 (op x0 x1) x0) = x1))
  have e982 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((e976 (i1 x0 x1) (op x0 x1)).symm : (op x0 x1) = (op (i1 x0 x1) (i3 (op x0 x1) (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (op (i1 x0 x1) h)) (e24 x0 x1)) : (op (i1 x0 x1) (i3 (op x0 x1) (i1 x0 x1))) = (op (i1 x0 x1) x1))).trans ((e9 x0 x1) : (op (i1 x0 x1) x1) = x0))
  have e1016 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e982 x0 (d5 x1 x0)).symm : x0 = (op x0 (d5 x1 x0))).trans ((e560 x0 x1) : (op x0 (d5 x1 x0)) = x1))
  intro ua ub
  exact (e1016 ua ua).symm.trans (e1016 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x1) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x2) (op x0 (op x2 x2))) x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x2) (op x0 (op x2 x2))) x2)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) (op c900 (op c910 c910))) = (op (op c901 c910) (op c901 (op c910 c910))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) x2)) = x1)
    have s2_4 : (op (op c900 c910) (op c900 (op c910 c910))) = (op (op c901 c910) (op c901 (op c910 c910))) := (hyp : (op (op c900 c910) (op c900 (op c910 c910))) = (op (op c901 c910) (op c901 (op c910 c910))))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op c900 c900) (op (op (op c900 c910) (op c900 (op c910 c910))) c910))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op h c910))) s2_4) : (op (op c900 c900) (op (op (op c900 c910) (op c900 (op c910 c910))) c910)) = (op (op c900 c900) (op (op (op c901 c910) (op c901 (op c910 c910))) c910)))).trans ((s2_3 c900 c901 c910) : (op (op c900 c900) (op (op (op c901 c910) (op c901 (op c910 c910))) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op (i1 x2 x1) (op x1 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 (op x1 x1)))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 (op x1 x1)))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x0 (op x1 x1))) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) (op x0 (op x1 x1))) x1) x0 (e2 x1 (op (op x0 x1) (op x0 (op x1 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) x2)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x0 (op x1 x1))) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) (op x0 (op x1 x1))) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op (i1 x2 x1) (op x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h x1) (op h (op x1 x1))), (e6 h x1)⟩) (op (op (i1 x2 x1) x1) (op (i1 x2 x1) (op x1 x1))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x0 (op x1 x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 (op x1 x1))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 x1) (op x0 (op x1 x1))) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x0 x1) (op x0 (op x1 x1))) x1)).trans ((e6 x0 x1) : (i1 (op (op x0 x1) (op x0 (op x1 x1))) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) x1) (op (i1 x0 x1) (op x1 x1)))).trans ((e7 x1 x0) : (op (op (i1 x0 x1) x1) (op (i1 x0 x1) (op x1 x1))) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d1 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x2))) (e9 x1 x2).symm) : (op (op x0 x0) (op (d1 x1 x2) x2)) = (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) x2))).trans ((e4 x0 x1 x2) : (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) x2)) = x1))
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e19 : ∀ (x0 : M), (op (d1 x0 x0) x0) = (d2 x0) := fun x0 => ((e18 x0).symm : (op (d1 x0 x0) x0) = (d2 x0))
  have e20 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e18 x1)) : (op (op x0 x0) (d2 x1)) = (op (op x0 x0) (op (d1 x1 x1) x1))).trans ((e16 x0 x1 x1) : (op (op x0 x0) (op (d1 x1 x1) x1)) = x1))
  have e23 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x0) (op x3 x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op h x2))) (fun (h : M) => ⟨(d1 h x2), (e16 x0 h x2)⟩) (d1 (op (op x0 x0) (op x3 x2)) x2) x3 (e16 x0 (op (op x0 x0) (op x3 x2)) x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x0) (op x1 x2)) x2) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (d1 (op (op x0 x0) (op x1 x2)) x2) = x1)
  obtain ⟨d3, e30⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e31 : ∀ (x0 : M), (op (op x0 x0) x0) = (d3 x0) := fun x0 => ((e30 x0).symm : (op (op x0 x0) x0) = (d3 x0))
  have e44 : ∀ (x0 x1 : M), (d3 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e31 (op (d1 x0 x1) x1)).symm : (d3 (op (d1 x0 x1) x1)) = (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1))).trans ((e16 (op (d1 x0 x1) x1) x0 x1) : (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1)) = x0))
  obtain ⟨d4, e46⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e47 : ∀ (x0 : M), (d3 x0) = (d4 x0) := fun x0 => (((e31 x0).symm : (d3 x0) = (op (op x0 x0) x0)).trans ((e46 x0).symm : (op (op x0 x0) x0) = (d4 x0)))
  obtain ⟨d5, e63⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e64 : ∀ (x0 : M), (d2 x0) = (d5 x0) := fun x0 => (((e19 x0).symm : (d2 x0) = (op (d1 x0 x0) x0)).trans ((e63 x0).symm : (op (d1 x0 x0) x0) = (d5 x0)))
  have e77 : ∀ (x0 : M), (d1 (d1 x0 x0) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e9 x0 x0).symm) : (d1 (d1 x0 x0) (op x0 x0)) = (d1 (op (op x0 x0) (op x0 (op x0 x0))) (op x0 x0))).trans ((e24 x0 x0 (op x0 x0)) : (d1 (op (op x0 x0) (op x0 (op x0 x0))) (op x0 x0)) = x0))
  have e84 : ∀ (x0 x1 : M), (op (op x0 x0) (d5 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e64 x1).symm) : (op (op x0 x0) (d5 x1)) = (op (op x0 x0) (d2 x1))).trans ((e20 x0 x1) : (op (op x0 x0) (d2 x1)) = x1))
  obtain ⟨d6, e91⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e92 : ∀ (x0 : M), (d4 x0) = (d6 x0) := fun x0 => ((((e47 x0).symm : (d4 x0) = (d3 x0)).trans ((e31 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e91 x0).symm : (op (op x0 x0) x0) = (d6 x0)))
  have e99 : ∀ (x0 x1 : M), (d6 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => ((((e92 (op (d1 x0 x1) x1)).symm : (d6 (op (d1 x0 x1) x1)) = (d4 (op (d1 x0 x1) x1))).trans ((e47 (op (d1 x0 x1) x1)).symm : (d4 (op (d1 x0 x1) x1)) = (d3 (op (d1 x0 x1) x1)))).trans ((e44 x0 x1) : (d3 (op (d1 x0 x1) x1)) = x0))
  obtain ⟨d7, e101⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e102 : ∀ (x0 : M), (d5 x0) = (d7 x0) := fun x0 => ((((e64 x0).symm : (d5 x0) = (d2 x0)).trans ((e19 x0).symm : (d2 x0) = (op (d1 x0 x0) x0))).trans ((e101 x0).symm : (op (d1 x0 x0) x0) = (d7 x0)))
  have e120 : ∀ (x0 x1 : M), (op (op x0 x0) (d7 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e102 x1).symm) : (op (op x0 x0) (d7 x1)) = (op (op x0 x0) (d5 x1))).trans ((e84 x0 x1) : (op (op x0 x0) (d5 x1)) = x1))
  obtain ⟨d8, e127⟩ : ∃ d8 : M → M, ∀ (x0 : M), (d8 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e128 : ∀ (x0 : M), (d6 x0) = (d8 x0) := fun x0 => (((((e92 x0).symm : (d6 x0) = (d4 x0)).trans ((e47 x0).symm : (d4 x0) = (d3 x0))).trans ((e31 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e127 x0).symm : (op (op x0 x0) x0) = (d8 x0)))
  have e135 : ∀ (x0 x1 : M), (d8 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e128 (op (d1 x0 x1) x1)).symm : (d8 (op (d1 x0 x1) x1)) = (d6 (op (d1 x0 x1) x1))).trans ((e99 x0 x1) : (d6 (op (d1 x0 x1) x1)) = x0))
  have e136 : ∀ (x1 x2 : M), (op (d1 (d8 x2) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d8 h)) (fun (h : M) => ⟨(op (d1 h x1) x1), (e135 h x1)⟩) (op (d1 (d8 x2) x1) x1) x2 (e135 (d8 x2) x1)
  obtain ⟨d9, e137⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e138 : ∀ (x0 : M), (d7 x0) = (d9 x0) := fun x0 => (((((e102 x0).symm : (d7 x0) = (d5 x0)).trans ((e64 x0).symm : (d5 x0) = (d2 x0))).trans ((e19 x0).symm : (d2 x0) = (op (d1 x0 x0) x0))).trans ((e137 x0).symm : (op (d1 x0 x0) x0) = (d9 x0)))
  have e140 : ∀ (x0 : M), (d9 (d8 x0)) = x0 := fun x0 => (((e137 (d8 x0)) : (d9 (d8 x0)) = (op (d1 (d8 x0) (d8 x0)) (d8 x0))).trans ((e136 (d8 x0) x0) : (op (d1 (d8 x0) (d8 x0)) (d8 x0)) = x0))
  have e148 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = (d9 x0) := fun x0 x1 => (((e140 (op (d1 x0 x1) x1)).symm : (op (d1 x0 x1) x1) = (d9 (d8 (op (d1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d9 h)) (e135 x0 x1)) : (d9 (d8 (op (d1 x0 x1) x1))) = (d9 x0)))
  have e156 : ∀ (x0 x1 : M), (op (op x0 x0) (d9 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e138 x1).symm) : (op (op x0 x0) (d9 x1)) = (op (op x0 x0) (d7 x1))).trans ((e120 x0 x1) : (op (op x0 x0) (d7 x1)) = x1))
  have e157 : ∀ (x0 x2 : M), (d9 (op (op x0 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(d9 h), (e156 x0 h)⟩) (d9 (op (op x0 x0) x2)) x2 (e156 x0 (op (op x0 x0) x2))
  have e158 : ∀ (x0 x1 : M), (d9 (op (op x0 x0) x1)) = x1 := fun x0 x1 => ((e157 x0 x1) : (d9 (op (op x0 x0) x1)) = x1)
  have e162 : ∀ (x0 x2 : M), (op (op x0 x0) (d9 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d9 h)) (fun (h : M) => ⟨(op (op x0 x0) h), (e158 x0 h)⟩) (op (op x0 x0) (d9 x2)) x2 (e158 x0 (d9 x2))
  obtain ⟨d10, e163⟩ : ∃ d10 : M → M, ∀ (x0 : M), (d10 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e164 : ∀ (x0 : M), (d8 x0) = (d10 x0) := fun x0 => ((((((e128 x0).symm : (d8 x0) = (d6 x0)).trans ((e92 x0).symm : (d6 x0) = (d4 x0))).trans ((e47 x0).symm : (d4 x0) = (d3 x0))).trans ((e31 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e163 x0).symm : (op (op x0 x0) x0) = (d10 x0)))
  have e165 : ∀ (x0 : M), (d9 (d10 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d9 h)) (e163 x0)) : (d9 (d10 x0)) = (d9 (op (op x0 x0) x0))).trans ((e158 x0 x0) : (d9 (op (op x0 x0) x0)) = x0))
  have e166 : ∀ (x0 : M), (d10 (d9 x0)) = x0 := fun x0 => (((e163 (d9 x0)) : (d10 (d9 x0)) = (op (op (d9 x0) (d9 x0)) (d9 x0))).trans ((e162 (d9 x0) x0) : (op (op (d9 x0) (d9 x0)) (d9 x0)) = x0))
  have e169 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d10 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e165 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d9 (d10 x1)))).trans ((e156 x0 (d10 x1)) : (op (op x0 x0) (d9 (d10 x1))) = (d10 x1)))
  have e171 : ∀ (x0 x1 : M), (d10 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e164 (op (d1 x0 x1) x1)).symm : (d10 (op (d1 x0 x1) x1)) = (d8 (op (d1 x0 x1) x1))).trans ((e135 x0 x1) : (d8 (op (d1 x0 x1) x1)) = x0))
  have e174 : ∀ (x1 x2 : M), (d1 (d10 (op x2 x1)) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d10 (op h x1))) (fun (h : M) => ⟨(d1 h x1), (e171 h x1)⟩) (d1 (d10 (op x2 x1)) x1) x2 (e171 (d10 (op x2 x1)) x1)
  have e175 : ∀ (x0 x1 : M), (d1 (d10 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e174 x1 x0) : (d1 (d10 (op x0 x1)) x1) = x0)
  have e176 : ∀ (x0 x1 : M), (d10 (op x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d10 (op h x1))) (e11 x0 x1).symm) : (d10 (op x0 x1)) = (d10 (op (d1 (i1 x0 x1) x1) x1))).trans ((e171 (i1 x0 x1) x1) : (d10 (op (d1 (i1 x0 x1) x1) x1)) = (i1 x0 x1)))
  have e184 : ∀ (x0 : M), (d1 (d10 (d10 x0)) x0) = (op x0 x0) := fun x0 => (((((((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e164 x0).symm) : (d1 (d10 (d10 x0)) x0) = (d1 (d10 (d8 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e128 x0).symm) : (d1 (d10 (d8 x0)) x0) = (d1 (d10 (d6 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e92 x0).symm) : (d1 (d10 (d6 x0)) x0) = (d1 (d10 (d4 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e47 x0).symm) : (d1 (d10 (d4 x0)) x0) = (d1 (d10 (d3 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e31 x0).symm) : (d1 (d10 (d3 x0)) x0) = (d1 (d10 (op (op x0 x0) x0)) x0))).trans ((e175 (op x0 x0) x0) : (d1 (d10 (op (op x0 x0) x0)) x0) = (op x0 x0)))
  have e185 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (d10 x1) (d9 x1)) := fun x0 x1 => (((e175 (op x0 x0) (d9 x1)).symm : (op x0 x0) = (d1 (d10 (op (op x0 x0) (d9 x1))) (d9 x1))).trans ((congrArg (fun (h : M) => (d1 (d10 h) (d9 x1))) (e156 x0 x1)) : (d1 (d10 (op (op x0 x0) (d9 x1))) (d9 x1)) = (d1 (d10 x1) (d9 x1))))
  have e205 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e184 x0).symm : (op x0 x0) = (d1 (d10 (d10 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 (d10 (d10 x0)) h)) (e165 x0).symm) : (d1 (d10 (d10 x0)) x0) = (d1 (d10 (d10 x0)) (d9 (d10 x0))))).trans ((e185 x1 (d10 x0)).symm : (d1 (d10 (d10 x0)) (d9 (d10 x0))) = (op x1 x1)))
  have e213 : ∀ (x0 x1 : M), (d1 (op x0 x0) x0) = (op (d10 x0) (op x1 x1)) := fun x0 x1 => ((((e9 (op x0 x0) x0).symm : (d1 (op x0 x0) x0) = (op (op (op x0 x0) x0) (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (op (op x0 x0) x0) h)) (e205 (op x0 x0) x1)) : (op (op (op x0 x0) x0) (op (op x0 x0) (op x0 x0))) = (op (op (op x0 x0) x0) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 x1))) (e169 x0 x0)) : (op (op (op x0 x0) x0) (op x1 x1)) = (op (d10 x0) (op x1 x1))))
  have e215 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 x1) := fun x0 x1 => ((((e205 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e169 x1 (op x1 x1)) : (op (op x1 x1) (op x1 x1)) = (d10 (op x1 x1)))).trans ((e176 x1 x1) : (d10 (op x1 x1)) = (i1 x1 x1)))
  have e216 : ∀ (x0 x1 : M), (i1 x0 x0) = (i1 x1 x1) := fun x0 x1 => ((((e176 x0 x0).symm : (i1 x0 x0) = (d10 (op x0 x0))).trans ((congrArg (fun (h : M) => (d10 h)) (e205 x1 x0).symm) : (d10 (op x0 x0)) = (d10 (op x1 x1)))).trans ((e176 x1 x1) : (d10 (op x1 x1)) = (i1 x1 x1)))
  have e218 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e215 x0 x1)) : (d1 (op x0 x0) x1) = (d1 (i1 x1 x1) x1)).trans ((e11 x1 x1) : (d1 (i1 x1 x1) x1) = x1))
  have e227 : ∀ (x0 : M), (op x0 x0) = (i1 x0 x0) := fun x0 => ((((((e77 (op x0 x0)).symm : (op x0 x0) = (d1 (d1 (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d1 h (op (op x0 x0) (op x0 x0)))) (e218 x0 (op x0 x0))) : (d1 (d1 (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))) = (d1 (op x0 x0) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (d1 (op x0 x0) h)) (e169 x0 (op x0 x0))) : (d1 (op x0 x0) (op (op x0 x0) (op x0 x0))) = (d1 (op x0 x0) (d10 (op x0 x0))))).trans ((congrArg (fun (h : M) => (d1 (op x0 x0) h)) (e176 x0 x0)) : (d1 (op x0 x0) (d10 (op x0 x0))) = (d1 (op x0 x0) (i1 x0 x0)))).trans ((e218 x0 (i1 x0 x0)) : (d1 (op x0 x0) (i1 x0 x0)) = (i1 x0 x0)))
  have e238 : ∀ (x0 : M), (d1 (d1 x0 x0) (i1 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 (d1 x0 x0) h)) (e227 x0).symm) : (d1 (d1 x0 x0) (i1 x0 x0)) = (d1 (d1 x0 x0) (op x0 x0))).trans ((e77 x0) : (d1 (d1 x0 x0) (op x0 x0)) = x0))
  have e240 : ∀ (x0 : M), (op x0 (i1 x0 x0)) = (d9 (d1 x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h (i1 x0 x0))) (e238 x0).symm) : (op x0 (i1 x0 x0)) = (op (d1 (d1 x0 x0) (i1 x0 x0)) (i1 x0 x0))).trans ((e148 (d1 x0 x0) (i1 x0 x0)) : (op (d1 (d1 x0 x0) (i1 x0 x0)) (i1 x0 x0)) = (d9 (d1 x0 x0))))
  have e755 : ∀ (x0 x1 : M), (op (d10 x0) (i1 x1 x1)) = x0 := fun x0 x1 => (((((congrArg (fun (h : M) => (op (d10 x0) h)) (e227 x1).symm) : (op (d10 x0) (i1 x1 x1)) = (op (d10 x0) (op x1 x1))).trans ((e213 x0 x1).symm : (op (d10 x0) (op x1 x1)) = (d1 (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e227 x0)) : (d1 (op x0 x0) x0) = (d1 (i1 x0 x0) x0))).trans ((e11 x0 x0) : (d1 (i1 x0 x0) x0) = x0))
  have e764 : ∀ (x0 : M), (d9 (d1 (d10 x0) (d10 x0))) = x0 := fun x0 => (((e240 (d10 x0)).symm : (d9 (d1 (d10 x0) (d10 x0))) = (op (d10 x0) (i1 (d10 x0) (d10 x0)))).trans ((e755 x0 (d10 x0)) : (op (d10 x0) (i1 (d10 x0) (d10 x0))) = x0))
  have e803 : ∀ (x1 : M), (d1 (d10 (d9 x1)) (d10 (d9 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d9 h)) (fun (h : M) => ⟨(d1 (d10 h) (d10 h)), (e764 h)⟩) (d1 (d10 (d9 x1)) (d10 (d9 x1))) x1 (e764 (d9 x1))
  have e804 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d1 x0 h)) (e166 x0).symm) : (d1 x0 x0) = (d1 x0 (d10 (d9 x0)))).trans ((congrArg (fun (h : M) => (d1 h (d10 (d9 x0)))) (e166 x0).symm) : (d1 x0 (d10 (d9 x0))) = (d1 (d10 (d9 x0)) (d10 (d9 x0))))).trans ((e803 x0) : (d1 (d10 (d9 x0)) (d10 (d9 x0))) = x0))
  have e847 : ∀ (x0 : M), (i1 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e804 x0).symm) : (i1 x0 x0) = (i1 (d1 x0 x0) x0)).trans ((e10 x0 x0) : (i1 (d1 x0 x0) x0) = x0))
  have e851 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e847 x0).symm : x0 = (i1 x0 x0)).trans ((e216 x0 x1) : (i1 x0 x0) = (i1 x1 x1))).trans ((e847 x1) : (i1 x1 x1) = x1))
  intro ua ub
  exact (e851 ua ua).symm.trans (e851 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x2) (op x0 (op x2 x2))) x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

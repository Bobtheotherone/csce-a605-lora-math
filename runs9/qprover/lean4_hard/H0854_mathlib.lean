import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x3 x1))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x3 x1))) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x0))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x2 x0))) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 (op c900 c910))) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 (op c900 c910))) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c900 (op c900 c910))) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 (op c900 (op c900 c910))) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op c900 (op c900 c910))) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 c910)) = (op c901 (op c911 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x0))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x2 x0))) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) x0) (op x0 x0))) (s4_5 x0 x0 x0 x1).symm) : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (op (op (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) x0) (op x0 x0))) (op x0 x2)) x0) (op x0 x0))).trans ((s4_5 x0 (op (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) x0) x0 x2) : (op (op (op (op x0 (op (op (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) x0) (op x0 x0))) (op x0 x2)) x0) (op x0 x0)) = x2))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s4_14 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_24 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_16 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_16 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_30 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_24 (op x0 (op x0 x1)) x0).symm : x0 = (op (op (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((s4_16 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_30 c900 c900).symm : c900 = c900).trans ((s4_30 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i2 x3 x1 x2) (op x2 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 x1))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 x1))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x2 x1)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op x0 (op x2 x1)) x1 x2) x0 (e4 x1 x2 (op x0 (op x2 x1)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x0))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x2 x0))) (op x0 x3)) x0) (op x0 x0)) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) (op x2 x1)) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (i2 x0 x1 x2) (op x2 x1)) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e5 x0 x2 x1) : (i2 (op x0 (op x1 x2)) x2 x1) = x0)
  have e14 : ∀ (x0 x1 x2 : M), (op (i2 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 (i1 x1 x2) x2) h)) (e7 x2 x1).symm) : (op (i2 x0 (i1 x1 x2) x2) x1) = (op (i2 x0 (i1 x1 x2) x2) (op x2 (i1 x1 x2)))).trans ((e9 x0 (i1 x1 x2) x2) : (op (i2 x0 (i1 x1 x2) x2) (op x2 (i1 x1 x2))) = x0))
  obtain ⟨d1, e21⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i2 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i2 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e21 x0 x1)) : (op (d1 x0 x1) x1) = (op (i2 x0 (i1 x1 x0) x0) x1)).trans ((e14 x0 x1 x0) : (op (i2 x0 (i1 x1 x0) x0) x1) = x0))
  have e67 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 (op x2 x0))) (op x0 (op x4 (op x0 x0)))) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x1 (op x2 x0))) (op x0 h)) x0), (e6 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 (op x2 x0))) (op x0 (op x4 (op x0 x0)))) x0) x4 (e6 x0 x1 x2 (op x4 (op x0 x0)))
  obtain ⟨d2, e68⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 (op x0 (op x0 x1))) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x0 (op x0 x1))) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e68 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x0 (op x0 x1))) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 x1))) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e71 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e68 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) x1))) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e67 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) x1))) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e72 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 x0))) (op x0 (op x3 (op x0 x0)))) x0) = x3 := fun x0 x1 x2 x3 => ((e67 x0 x1 x2 x3) : (op (op (op x0 (op x1 (op x2 x0))) (op x0 (op x3 (op x0 x0)))) x0) = x3)
  have e96 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d2 x1 x0)) := fun x0 x1 => (((e8 (d2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d2 x1 x0))) (e70 x1 x0)) : (i1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0)) = (i1 x1 (d2 x1 x0))))
  have e98 : ∀ (x0 x1 : M), (i2 x0 x1 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1 x1)) (e70 x0 x1).symm) : (i2 x0 x1 x1) = (i2 (op (d2 x0 x1) (op x1 x1)) x1 x1)).trans ((e10 (d2 x0 x1) x1 x1) : (i2 (op (d2 x0 x1) (op x1 x1)) x1 x1) = (d2 x0 x1)))
  obtain ⟨d4, e117⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e118 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e117 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d4 x0 x1))
  have e136 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d4 (d1 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e23 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (d1 x0 x1) x1) (op x1 x1))).trans ((e118 (d1 x0 x1) x1) : (op (op (d1 x0 x1) x1) (op x1 x1)) = (d4 (d1 x0 x1) x1)))
  have e141 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e118 x0 x1).symm) : (d2 (d4 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x1)) x1)).trans ((e71 (op x0 x1) x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e179 : ∀ (x0 x1 x2 : M), (d2 (op x0 (i1 x1 (d2 x1 x2))) x2) = x0 := fun x0 x1 x2 => ((((e98 (op x0 (i1 x1 (d2 x1 x2))) x2).symm : (d2 (op x0 (i1 x1 (d2 x1 x2))) x2) = (i2 (op x0 (i1 x1 (d2 x1 x2))) x2 x2)).trans ((congrArg (fun (h : M) => (i2 (op x0 h) x2 x2)) (e96 x2 x1).symm) : (i2 (op x0 (i1 x1 (d2 x1 x2))) x2 x2) = (i2 (op x0 (op x2 x2)) x2 x2))).trans ((e10 x0 x2 x2) : (i2 (op x0 (op x2 x2)) x2 x2) = x0))
  have e251 : ∀ (x1 x2 x3 : M), (op (d2 x3 x2) (i1 x1 (d2 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d2 x1 x2))), (e179 h x1 x2)⟩) (op (d2 x3 x2) (i1 x1 (d2 x1 x2))) x3 (e179 (d2 x3 x2) x1 x2)
  obtain ⟨d5, e252⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d2 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e253 : ∀ (x0 x1 : M), (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1) := fun x0 x1 => ((e252 x0 x1).symm : (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1))
  have e255 : ∀ (x0 x1 : M), (d5 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e252 (d2 x0 x1) x1) : (d5 (d2 x0 x1) x1) = (op (d2 x0 x1) (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1)))).trans ((e251 (d2 x0 x1) x1 x0) : (op (d2 x0 x1) (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1))) = x0))
  have e271 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e141 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d2 (d4 x0 x1) x1) x1)).trans ((e255 (d4 x0 x1) x1) : (d5 (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e280 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = (d5 x0 x1) := fun x0 x1 => ((((e136 x0 x1).symm : (d4 (d1 x0 x1) x1) = (op x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e96 x1 x0)) : (op x0 (op x1 x1)) = (op x0 (i1 x0 (d2 x0 x1))))).trans ((e253 x0 x1) : (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1)))
  have e3137 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 x0))) (op x0 (d5 x3 x0))) x0) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op x2 x0))) (op x0 h)) x0)) (e280 x3 x0).symm) : (op (op (op x0 (op x1 (op x2 x0))) (op x0 (d5 x3 x0))) x0) = (op (op (op x0 (op x1 (op x2 x0))) (op x0 (d4 (d1 x3 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op x2 x0))) (op x0 h)) x0)) (e136 x3 x0).symm) : (op (op (op x0 (op x1 (op x2 x0))) (op x0 (d4 (d1 x3 x0) x0))) x0) = (op (op (op x0 (op x1 (op x2 x0))) (op x0 (op x3 (op x0 x0)))) x0))).trans ((e72 x0 x1 x2 x3) : (op (op (op x0 (op x1 (op x2 x0))) (op x0 (op x3 (op x0 x0)))) x0) = x3))
  have e3138 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x1 (op x2 x0))) (op x0 (d5 (op x4 x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 (op x2 x0))) (op x0 (d5 h x0))), (e3137 x0 x1 x2 h)⟩) (op (op x0 (op x1 (op x2 x0))) (op x0 (d5 (op x4 x0) x0))) x4 (e3137 x0 x1 x2 (op x4 x0))
  have e3139 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op x2 x0))) (op x0 (d4 x3 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 (op x2 x0))) (op x0 h))) (e271 x3 x0).symm) : (op (op x0 (op x1 (op x2 x0))) (op x0 (d4 x3 x0))) = (op (op x0 (op x1 (op x2 x0))) (op x0 (d5 (op x3 x0) x0)))).trans ((e3138 x0 x1 x2 x3) : (op (op x0 (op x1 (op x2 x0))) (op x0 (d5 (op x3 x0) x0))) = x3))
  have e3189 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d4 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d4 x2 x0)))) (e9 x1 x0 x0).symm) : (op (op x0 x1) (op x0 (d4 x2 x0))) = (op (op x0 (op (i2 x1 x0 x0) (op x0 x0))) (op x0 (d4 x2 x0)))).trans ((e3139 x0 (i2 x1 x0 x0) x0 x2) : (op (op x0 (op (i2 x1 x0 x0) (op x0 x0))) (op x0 (d4 x2 x0))) = x2))
  have e3330 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d4 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (d4 x2 x1)))) (e7 x1 x0).symm) : (op x0 (op x1 (d4 x2 x1))) = (op (op x1 (i1 x0 x1)) (op x1 (d4 x2 x1)))).trans ((e3189 x1 (i1 x0 x1) x2) : (op (op x1 (i1 x0 x1)) (op x1 (d4 x2 x1))) = x2))
  have e3415 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e9 x0 (d4 x1 x0) x0).symm : x0 = (op (i2 x0 (d4 x1 x0) x0) (op x0 (d4 x1 x0)))).trans ((e3330 (i2 x0 (d4 x1 x0) x0) x0 x1) : (op (i2 x0 (d4 x1 x0) x0) (op x0 (d4 x1 x0))) = x1))
  intro ua ub
  exact (e3415 ua ua).symm.trans (e3415 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x3 x1))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

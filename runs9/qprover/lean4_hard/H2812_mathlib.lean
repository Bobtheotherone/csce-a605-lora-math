import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x3)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x3)) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op (op c910 c910) (op c900 c900)) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c910) (op c900 c900)) h) c910) (op c910 c910))) s2_4) : (op (op (op (op (op c910 c910) (op c900 c900)) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op (op c910 c910) (op c900 c900)) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op (op c910 c910) (op c900 c900)) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c900) (op c910 c911)) = (op (op c901 c901) (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x0) h) (op x0 x2)) x0) (op x0 x0))) (s4_6 x0 x1).symm) : (op (op (op (op (op x0 x0) x1) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op (op x0 x0) (op x0 (i1 x1 x0))) (op x0 x2)) x0) (op x0 x0))).trans ((s4_5 x0 x0 (i1 x1 x0) x2) : (op (op (op (op (op x0 x0) (op x0 (i1 x1 x0))) (op x0 x2)) x0) (op x0 x0)) = x2))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s4_6 (op x1 x1) x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) (op x1 x1))).trans ((s4_10 x1 (i1 x0 (op x1 x1)) x2) : (op (op (op (op (op x1 x1) (i1 x0 (op x1 x1))) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_22 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_15 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_15 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_28 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_22 (op x0 (op x0 x1)) x0).symm : x0 = (op (op (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((s4_15 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_28 c900 c900).symm : c900 = c900).trans ((s4_28 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x0) (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x0) (op x1 x2)) x1 x2) x0 (e4 x1 x2 (op (op x0 x0) (op x1 x2)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x0) (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 x0) (op x1 x2)) x1 x2) = x0)
  have e13 : ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (op x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x1 x2)) (fun (h : M) => ⟨(op (op h h) (op x1 x2)), (e10 h x1 x2)⟩) (op (op (i2 x3 x1 x2) (i2 x3 x1 x2)) (op x1 x2)) x3 (e10 (i2 x3 x1 x2) x1 x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x0) (op x1 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x0) (op x1 x2)), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 x0) (op x1 x2)) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e14 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (i2 x0 x1 x2) (i2 x0 x1 x2)) (op x1 x2))).trans ((e13 x1 x2 x0) : (op (op (i2 x0 x1 x2) (i2 x0 x1 x2)) (op x1 x2)) = x0))
  have e20 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x0) x1) x2 (i1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 x0) h) x2 (i1 x1 x2))) (e7 x2 x1).symm) : (i2 (op (op x0 x0) x1) x2 (i1 x1 x2)) = (i2 (op (op x0 x0) (op x2 (i1 x1 x2))) x2 (i1 x1 x2))).trans ((e10 x0 x2 (i1 x1 x2)) : (i2 (op (op x0 x0) (op x2 (i1 x1 x2))) x2 (i1 x1 x2)) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x1) = (d1 x0 x2 (i1 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e7 x2 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op x2 (i1 x1 x2)))).trans ((e15 x0 x2 (i1 x1 x2)) : (op (op x0 x0) (op x2 (i1 x1 x2))) = (d1 x0 x2 (i1 x1 x2))))
  have e24 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x0)) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x0))) (e15 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (op x0 x0)) = (i1 (op (op x0 x0) (op x1 x2)) (op x0 x0))).trans ((e8 (op x0 x0) (op x1 x2)) : (i1 (op (op x0 x0) (op x1 x2)) (op x0 x0)) = (op x1 x2)))
  have e32 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 x2) x3 (i1 (op x1 x2) x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x3 (i1 (op x1 x2) x3))) (e15 x0 x1 x2).symm) : (i2 (d1 x0 x1 x2) x3 (i1 (op x1 x2) x3)) = (i2 (op (op x0 x0) (op x1 x2)) x3 (i1 (op x1 x2) x3))).trans ((e20 x0 (op x1 x2) x3) : (i2 (op (op x0 x0) (op x1 x2)) x3 (i1 (op x1 x2) x3)) = x0))
  have e34 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i1 (i1 x2 (op x0 x0)) x1)) = x2 := fun x0 x1 x2 => (((e23 x0 (i1 x2 (op x0 x0)) x1).symm : (d1 x0 x1 (i1 (i1 x2 (op x0 x0)) x1)) = (op (op x0 x0) (i1 x2 (op x0 x0)))).trans ((e7 (op x0 x0) x2) : (op (op x0 x0) (i1 x2 (op x0 x0))) = x2))
  have e40 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 (i1 x2 x1)) x3 (i1 x2 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x3 (i1 x2 x3))) (e23 x0 x2 x1).symm) : (i2 (d1 x0 x1 (i1 x2 x1)) x3 (i1 x2 x3)) = (i2 (op (op x0 x0) x2) x3 (i1 x2 x3))).trans ((e20 x0 x2 x3) : (i2 (op (op x0 x0) x2) x3 (i1 x2 x3)) = x0))
  obtain ⟨d2, e59⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (i1 (i1 x0 (op x1 x1)) x2) := ⟨fun x0 x1 x2 => (i1 (i1 x0 (op x1 x1)) x2), fun x0 x1 x2 => rfl⟩
  have e61 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d2 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 x1 h)) (e59 x2 x0 x1)) : (d1 x0 x1 (d2 x2 x0 x1)) = (d1 x0 x1 (i1 (i1 x2 (op x0 x0)) x1))).trans ((e34 x0 x1 x2) : (d1 x0 x1 (i1 (i1 x2 (op x0 x0)) x1)) = x2))
  have e69 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 x1)) = (op x2 (d2 x0 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 x1))) (e61 x1 x2 x0).symm) : (i1 x0 (op x1 x1)) = (i1 (d1 x1 x2 (d2 x0 x1 x2)) (op x1 x1))).trans ((e24 x1 x2 (d2 x0 x1 x2)) : (i1 (d1 x1 x2 (d2 x0 x1 x2)) (op x1 x1)) = (op x2 (d2 x0 x1 x2))))
  have e117 : ∀ (x1 x2 x3 x4 : M), (d1 (i2 x4 x3 (i1 x2 x3)) x1 (i1 x2 x1)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i2 h x3 (i1 x2 x3))) (fun (h : M) => ⟨(d1 h x1 (i1 x2 x1)), (e40 h x1 x2 x3)⟩) (d1 (i2 x4 x3 (i1 x2 x3)) x1 (i1 x2 x1)) x4 (e40 (i2 x4 x3 (i1 x2 x3)) x1 x2 x3)
  obtain ⟨d3, e118⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 x0 x0 (i1 x1 x0)) := ⟨fun x0 x1 => (d1 x0 x0 (i1 x1 x0)), fun x0 x1 => rfl⟩
  have e119 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 x0 x1) := fun x0 x1 => (((e23 x0 x1 x0) : (op (op x0 x0) x1) = (d1 x0 x0 (i1 x1 x0))).trans ((e118 x0 x1).symm : (d1 x0 x0 (i1 x1 x0)) = (d3 x0 x1)))
  have e120 : ∀ (x0 x1 x2 : M), (i2 (d3 x0 x1) x2 (i1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x2 (i1 x1 x2))) (e118 x0 x1)) : (i2 (d3 x0 x1) x2 (i1 x1 x2)) = (i2 (d1 x0 x0 (i1 x1 x0)) x2 (i1 x1 x2))).trans ((e40 x0 x0 x1 x2) : (i2 (d1 x0 x0 (i1 x1 x0)) x2 (i1 x1 x2)) = x0))
  have e121 : ∀ (x0 x1 x2 : M), (d3 (i2 x0 x1 (i1 x2 x1)) x2) = x0 := fun x0 x1 x2 => (((e118 (i2 x0 x1 (i1 x2 x1)) x2) : (d3 (i2 x0 x1 (i1 x2 x1)) x2) = (d1 (i2 x0 x1 (i1 x2 x1)) (i2 x0 x1 (i1 x2 x1)) (i1 x2 (i2 x0 x1 (i1 x2 x1))))).trans ((e117 (i2 x0 x1 (i1 x2 x1)) x2 x1 x0) : (d1 (i2 x0 x1 (i1 x2 x1)) (i2 x0 x1 (i1 x2 x1)) (i1 x2 (i2 x0 x1 (i1 x2 x1)))) = x0))
  have e127 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i1 x2 x1)) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 (i1 x2 x1))) (e120 x0 x2 x1).symm) : (d1 x0 x1 (i1 x2 x1)) = (d1 (i2 (d3 x0 x2) x1 (i1 x2 x1)) x1 (i1 x2 x1))).trans ((e17 (d3 x0 x2) x1 (i1 x2 x1)) : (d1 (i2 (d3 x0 x2) x1 (i1 x2 x1)) x1 (i1 x2 x1)) = (d3 x0 x2)))
  have e132 : ∀ (x1 x2 x3 : M), (i2 (d3 x3 x2) x1 (i1 x2 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x2)) (fun (h : M) => ⟨(i2 h x1 (i1 x2 x1)), (e121 h x1 x2)⟩) (i2 (d3 x3 x2) x1 (i1 x2 x1)) x3 (e121 (d3 x3 x2) x1 x2)
  obtain ⟨d4, e133⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i2 x0 x0 (i1 x1 x0)) := ⟨fun x0 x1 => (i2 x0 x0 (i1 x1 x0)), fun x0 x1 => rfl⟩
  have e134 : ∀ (x0 x1 : M), (i2 x0 x0 (i1 x1 x0)) = (d4 x0 x1) := fun x0 x1 => ((e133 x0 x1).symm : (i2 x0 x0 (i1 x1 x0)) = (d4 x0 x1))
  have e135 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e133 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (i2 x0 x0 (i1 x1 x0)) x1)).trans ((e121 x0 x0 x1) : (d3 (i2 x0 x0 (i1 x1 x0)) x1) = x0))
  have e136 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e133 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (i2 (d3 x0 x1) (d3 x0 x1) (i1 x1 (d3 x0 x1)))).trans ((e132 (d3 x0 x1) x1 x0) : (i2 (d3 x0 x1) (d3 x0 x1) (i1 x1 (d3 x0 x1))) = x0))
  have e141 : ∀ (x0 x1 x2 : M), (d3 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (op x1 x2))) (e32 x0 x1 x2 x0).symm) : (d3 x0 (op x1 x2)) = (d3 (i2 (d1 x0 x1 x2) x0 (i1 (op x1 x2) x0)) (op x1 x2))).trans ((e121 (d1 x0 x1 x2) x0 (op x1 x2)) : (d3 (i2 (d1 x0 x1 x2) x0 (i1 (op x1 x2) x0)) (op x1 x2)) = (d1 x0 x1 x2)))
  have e145 : ∀ (x0 x1 : M), (d3 x0 (i1 x1 (op x0 x0))) = x1 := fun x0 x1 => (((e119 x0 (i1 x1 (op x0 x0))).symm : (d3 x0 (i1 x1 (op x0 x0))) = (op (op x0 x0) (i1 x1 (op x0 x0)))).trans ((e7 (op x0 x0) x1) : (op (op x0 x0) (i1 x1 (op x0 x0))) = x1))
  have e160 : ∀ (x0 x1 x2 : M), (d4 (d1 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => (((e134 (d1 x0 x1 x2) (op x1 x2)).symm : (d4 (d1 x0 x1 x2) (op x1 x2)) = (i2 (d1 x0 x1 x2) (d1 x0 x1 x2) (i1 (op x1 x2) (d1 x0 x1 x2)))).trans ((e32 x0 x1 x2 (d1 x0 x1 x2)) : (i2 (d1 x0 x1 x2) (d1 x0 x1 x2) (i1 (op x1 x2) (d1 x0 x1 x2))) = x0))
  have e164 : ∀ (x0 x1 : M), (d4 x0 (i1 x0 (op x1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (i1 x0 (op x1 x1)))) (e145 x1 x0).symm) : (d4 x0 (i1 x0 (op x1 x1))) = (d4 (d3 x1 (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1)))).trans ((e136 x1 (i1 x0 (op x1 x1))) : (d4 (d3 x1 (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1))) = x1))
  have e175 : ∀ (x0 x2 : M), (op (d4 x0 (i1 x0 x2)) (d4 x0 (i1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 (i1 x0 h))) (fun (h : M) => ⟨(op h h), (e164 x0 h)⟩) (op (d4 x0 (i1 x0 x2)) (d4 x0 (i1 x0 x2))) x2 (e164 x0 (d4 x0 (i1 x0 x2)))
  have e176 : ∀ (x0 x1 : M), (op (d4 x0 (i1 x0 x1)) (d4 x0 (i1 x0 x1))) = x1 := fun x0 x1 => ((e175 x0 x1) : (op (d4 x0 (i1 x0 x1)) (d4 x0 (i1 x0 x1))) = x1)
  have e178 : ∀ (x0 x1 x2 : M), (d4 x0 (op x1 (d2 x0 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 x0 h)) (e69 x0 x2 x1).symm) : (d4 x0 (op x1 (d2 x0 x2 x1))) = (d4 x0 (i1 x0 (op x2 x2)))).trans ((e164 x0 x2) : (d4 x0 (i1 x0 (op x2 x2))) = x2))
  have e219 : ∀ (x0 x1 x3 : M), (op x1 (d2 x0 (d4 x0 x3) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(op x1 (d2 x0 h x1)), (e178 x0 x1 h)⟩) (op x1 (d2 x0 (d4 x0 x3) x1)) x3 (e178 x0 x1 (d4 x0 x3))
  obtain ⟨d5, e220⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (d2 x1 x0 x0)) := ⟨fun x0 x1 => (op x0 (d2 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e221 : ∀ (x0 x1 : M), (i1 x0 (op x1 x1)) = (d5 x1 x0) := fun x0 x1 => (((e69 x0 x1 x1) : (i1 x0 (op x1 x1)) = (op x1 (d2 x0 x1 x1))).trans ((e220 x1 x0).symm : (op x1 (d2 x0 x1 x1)) = (d5 x1 x0)))
  have e222 : ∀ (x0 x1 : M), (d4 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e220 x1 x0)) : (d4 x0 (d5 x1 x0)) = (d4 x0 (op x1 (d2 x0 x1 x1)))).trans ((e178 x0 x1 x1) : (d4 x0 (op x1 (d2 x0 x1 x1))) = x1))
  have e223 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e220 (d4 x0 x1) x0) : (d5 (d4 x0 x1) x0) = (op (d4 x0 x1) (d2 x0 (d4 x0 x1) (d4 x0 x1)))).trans ((e219 x0 (d4 x0 x1) x1) : (op (d4 x0 x1) (d2 x0 (d4 x0 x1) (d4 x0 x1))) = x1))
  have e230 : ∀ (x0 x1 : M), (d3 x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d5 x0 x1))) (e222 x1 x0).symm) : (d3 x0 (d5 x0 x1)) = (d3 (d4 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e135 x1 (d5 x0 x1)) : (d3 (d4 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e235 : ∀ (x0 x1 x2 : M), (d5 x0 (d1 x0 x1 x2)) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h (d1 x0 x1 x2))) (e160 x0 x1 x2).symm) : (d5 x0 (d1 x0 x1 x2)) = (d5 (d4 (d1 x0 x1 x2) (op x1 x2)) (d1 x0 x1 x2))).trans ((e223 (d1 x0 x1 x2) (op x1 x2)) : (d5 (d4 (d1 x0 x1 x2) (op x1 x2)) (d1 x0 x1 x2)) = (op x1 x2)))
  have e237 : ∀ (x0 x1 : M), (i1 x0 (d1 x1 x1 x1)) = (d5 (op x1 x1) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 x0 h)) (e141 x1 x1 x1).symm) : (i1 x0 (d1 x1 x1 x1)) = (i1 x0 (d3 x1 (op x1 x1)))).trans ((congrArg (fun (h : M) => (i1 x0 h)) (e119 x1 (op x1 x1)).symm) : (i1 x0 (d3 x1 (op x1 x1))) = (i1 x0 (op (op x1 x1) (op x1 x1))))).trans ((e221 x0 (op x1 x1)) : (i1 x0 (op (op x1 x1) (op x1 x1))) = (d5 (op x1 x1) x0)))
  have e323 : ∀ (x0 x1 : M), (d5 (op x0 x0) (op (d1 x0 x0 x0) x1)) = x1 := fun x0 x1 => (((e237 (op (d1 x0 x0 x0) x1) x0).symm : (d5 (op x0 x0) (op (d1 x0 x0 x0) x1)) = (i1 (op (d1 x0 x0 x0) x1) (d1 x0 x0 x0))).trans ((e8 (d1 x0 x0 x0) x1) : (i1 (op (d1 x0 x0 x0) x1) (d1 x0 x0 x0)) = x1))
  obtain ⟨d6, e338⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (d1 x1 x1 x1) x0) := ⟨fun x0 x1 => (op (d1 x1 x1 x1) x0), fun x0 x1 => rfl⟩
  have e340 : ∀ (x0 x1 : M), (d5 (op x0 x0) (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op x0 x0) h)) (e338 x1 x0)) : (d5 (op x0 x0) (d6 x1 x0)) = (d5 (op x0 x0) (op (d1 x0 x0 x0) x1))).trans ((e323 x0 x1) : (d5 (op x0 x0) (op (d1 x0 x0 x0) x1)) = x1))
  have e346 : ∀ (x0 x1 x2 : M), (d5 x0 (d6 x1 (d4 x2 (i1 x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h (d6 x1 (d4 x2 (i1 x2 x0))))) (e176 x2 x0).symm) : (d5 x0 (d6 x1 (d4 x2 (i1 x2 x0)))) = (d5 (op (d4 x2 (i1 x2 x0)) (d4 x2 (i1 x2 x0))) (d6 x1 (d4 x2 (i1 x2 x0))))).trans ((e340 (d4 x2 (i1 x2 x0)) x1) : (d5 (op (d4 x2 (i1 x2 x0)) (d4 x2 (i1 x2 x0))) (d6 x1 (d4 x2 (i1 x2 x0)))) = x1))
  have e347 : ∀ (x0 x1 : M), (op x0 x0) = (d4 (d6 x1 x0) x1) := fun x0 x1 => (((e222 (d6 x1 x0) (op x0 x0)).symm : (op x0 x0) = (d4 (d6 x1 x0) (d5 (op x0 x0) (d6 x1 x0)))).trans ((congrArg (fun (h : M) => (d4 (d6 x1 x0) h)) (e340 x0 x1)) : (d4 (d6 x1 x0) (d5 (op x0 x0) (d6 x1 x0))) = (d4 (d6 x1 x0) x1)))
  have e370 : ∀ (x0 x1 x2 : M), (op (d4 (d6 x0 x1) x0) x2) = (d3 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e347 x1 x0).symm) : (op (d4 (d6 x0 x1) x0) x2) = (op (op x1 x1) x2)).trans ((e119 x1 x2) : (op (op x1 x1) x2) = (d3 x1 x2)))
  have e371 : ∀ (x0 x1 x2 : M), (d4 (d6 x0 (d4 x1 (i1 x1 x2))) x0) = x2 := fun x0 x1 x2 => (((e347 (d4 x1 (i1 x1 x2)) x0).symm : (d4 (d6 x0 (d4 x1 (i1 x1 x2))) x0) = (op (d4 x1 (i1 x1 x2)) (d4 x1 (i1 x1 x2)))).trans ((e176 x1 x2) : (op (d4 x1 (i1 x1 x2)) (d4 x1 (i1 x1 x2))) = x2))
  have e393 : ∀ (x0 x2 x3 : M), (d6 (d5 x0 x3) (d4 x2 (i1 x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d5 x0 h)) (fun (h : M) => ⟨(d6 h (d4 x2 (i1 x2 x0))), (e346 x0 h x2)⟩) (d6 (d5 x0 x3) (d4 x2 (i1 x2 x0))) x3 (e346 x0 (d5 x0 x3) x2)
  obtain ⟨d7, e394⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d6 x0 (d4 x0 (i1 x0 x1))) := ⟨fun x0 x1 => (d6 x0 (d4 x0 (i1 x0 x1))), fun x0 x1 => rfl⟩
  have e396 : ∀ (x0 x1 : M), (d5 x0 (d7 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 x0 h)) (e394 x1 x0)) : (d5 x0 (d7 x1 x0)) = (d5 x0 (d6 x1 (d4 x1 (i1 x1 x0))))).trans ((e346 x0 x1 x1) : (d5 x0 (d6 x1 (d4 x1 (i1 x1 x0)))) = x1))
  have e397 : ∀ (x0 x1 : M), (d7 (d5 x0 x1) x0) = x1 := fun x0 x1 => (((e394 (d5 x0 x1) x0) : (d7 (d5 x0 x1) x0) = (d6 (d5 x0 x1) (d4 (d5 x0 x1) (i1 (d5 x0 x1) x0)))).trans ((e393 x0 (d5 x0 x1) x1) : (d6 (d5 x0 x1) (d4 (d5 x0 x1) (i1 (d5 x0 x1) x0))) = x1))
  have e406 : ∀ (x0 x1 : M), (d3 x0 x1) = (d7 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 x0 h)) (e396 x0 x1).symm) : (d3 x0 x1) = (d3 x0 (d5 x0 (d7 x1 x0)))).trans ((e230 x0 (d7 x1 x0)) : (d3 x0 (d5 x0 (d7 x1 x0))) = (d7 x1 x0)))
  have e413 : ∀ (x0 x1 x2 : M), (d7 (op x0 x1) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d7 h x2)) (e235 x2 x0 x1).symm) : (d7 (op x0 x1) x2) = (d7 (d5 x2 (d1 x2 x0 x1)) x2)).trans ((e397 x2 (d1 x2 x0 x1)) : (d7 (d5 x2 (d1 x2 x0 x1)) x2) = (d1 x2 x0 x1)))
  have e448 : ∀ (x0 x1 x2 : M), (op (d4 (d6 x0 x1) x0) x2) = (d7 x2 x1) := fun x0 x1 x2 => (((e370 x0 x1 x2) : (op (d4 (d6 x0 x1) x0) x2) = (d3 x1 x2)).trans ((e406 x1 x2) : (d3 x1 x2) = (d7 x2 x1)))
  have e466 : ∀ (x0 x1 x3 : M), (d4 x1 (i1 x1 (d4 (d6 x0 x3) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d4 (d6 x0 h) x0)) (fun (h : M) => ⟨(d4 x1 (i1 x1 h)), (e371 x0 x1 h)⟩) (d4 x1 (i1 x1 (d4 (d6 x0 x3) x0))) x3 (e371 x0 x1 (d4 (d6 x0 x3) x0))
  obtain ⟨d8, e467⟩ : ∃ d8 : M → M, ∀ (x0 : M), (d8 x0) = (d4 x0 (i1 x0 x0)) := ⟨fun x0 => (d4 x0 (i1 x0 x0)), fun x0 => rfl⟩
  have e469 : ∀ (x0 x1 : M), (d4 (d6 x0 (d8 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (d6 x0 h) x0)) (e467 x1)) : (d4 (d6 x0 (d8 x1)) x0) = (d4 (d6 x0 (d4 x1 (i1 x1 x1))) x0)).trans ((e371 x0 x1 x1) : (d4 (d6 x0 (d4 x1 (i1 x1 x1))) x0) = x1))
  have e470 : ∀ (x0 x1 : M), (d8 (d4 (d6 x0 x1) x0)) = x1 := fun x0 x1 => (((e467 (d4 (d6 x0 x1) x0)) : (d8 (d4 (d6 x0 x1) x0)) = (d4 (d4 (d6 x0 x1) x0) (i1 (d4 (d6 x0 x1) x0) (d4 (d6 x0 x1) x0)))).trans ((e466 x0 (d4 (d6 x0 x1) x0) x1) : (d4 (d4 (d6 x0 x1) x0) (i1 (d4 (d6 x0 x1) x0) (d4 (d6 x0 x1) x0))) = x1))
  have e471 : ∀ (x0 x1 x3 : M), (i1 x1 (d4 (d6 x0 (d4 x1 x3)) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d4 (d6 x0 (d4 x1 h)) x0)) (fun (h : M) => ⟨(i1 x1 h), (e371 x0 x1 h)⟩) (i1 x1 (d4 (d6 x0 (d4 x1 x3)) x0)) x3 (e371 x0 x1 (d4 (d6 x0 (d4 x1 x3)) x0))
  have e472 : ∀ (x0 x1 x2 : M), (i1 x0 (d4 (d6 x1 (d4 x0 x2)) x1)) = x2 := fun x0 x1 x2 => ((e471 x1 x0 x2) : (i1 x0 (d4 (d6 x1 (d4 x0 x2)) x1)) = x2)
  have e486 : ∀ (x0 x1 : M), (d7 x0 (d8 x1)) = (op x1 x0) := fun x0 x1 => (((e448 x0 (d8 x1) x0).symm : (d7 x0 (d8 x1)) = (op (d4 (d6 x0 (d8 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e469 x0 x1)) : (op (d4 (d6 x0 (d8 x1)) x0) x0) = (op x1 x0)))
  have e487 : ∀ (x0 x2 : M), (d4 (d6 x0 (d8 x2)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d8 h)) (fun (h : M) => ⟨(d4 (d6 x0 h) x0), (e470 x0 h)⟩) (d4 (d6 x0 (d8 x2)) x0) x2 (e470 x0 (d8 x2))
  obtain ⟨d9, e488⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (d4 (d6 x0 x0) x0) := ⟨fun x0 => (d4 (d6 x0 x0) x0), fun x0 => rfl⟩
  have e489 : ∀ (x0 : M), (op x0 x0) = (d9 x0) := fun x0 => (((e347 x0 x0) : (op x0 x0) = (d4 (d6 x0 x0) x0)).trans ((e488 x0).symm : (d4 (d6 x0 x0) x0) = (d9 x0)))
  have e490 : ∀ (x0 : M), (d8 (d9 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d8 h)) (e488 x0)) : (d8 (d9 x0)) = (d8 (d4 (d6 x0 x0) x0))).trans ((e470 x0 x0) : (d8 (d4 (d6 x0 x0) x0)) = x0))
  have e491 : ∀ (x0 : M), (d9 (d8 x0)) = x0 := fun x0 => (((e488 (d8 x0)) : (d9 (d8 x0)) = (d4 (d6 (d8 x0) (d8 x0)) (d8 x0))).trans ((e487 (d8 x0) x0) : (d4 (d6 (d8 x0) (d8 x0)) (d8 x0)) = x0))
  have e529 : ∀ (x0 x1 x3 : M), (d4 (d6 x1 (d4 x0 (i1 x0 x3))) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d4 (d6 x1 (d4 x0 h)) x1), (e472 x0 x1 h)⟩) (d4 (d6 x1 (d4 x0 (i1 x0 x3))) x1) x3 (e472 x0 x1 (i1 x0 x3))
  obtain ⟨d10, e530⟩ : ∃ d10 : M → M → M, ∀ (x0 x1 : M), (d10 x0 x1) = (d4 (d6 x0 (d4 x1 x0)) x0) := ⟨fun x0 x1 => (d4 (d6 x0 (d4 x1 x0)) x0), fun x0 x1 => rfl⟩
  have e533 : ∀ (x0 x1 : M), (d10 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e530 (i1 x0 x1) x0) : (d10 (i1 x0 x1) x0) = (d4 (d6 (i1 x0 x1) (d4 x0 (i1 x0 x1))) (i1 x0 x1))).trans ((e529 x0 (i1 x0 x1) x1) : (d4 (d6 (i1 x0 x1) (d4 x0 (i1 x0 x1))) (i1 x0 x1)) = x1))
  have e563 : ∀ (x0 x1 : M), (d10 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d10 h (op x1 x0))) (e8 x1 x0).symm) : (d10 x0 (op x1 x0)) = (d10 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e533 (op x1 x0) x1) : (d10 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e608 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d8 x0) x1 x2) := fun x0 x1 x2 => (((e486 (op x1 x2) x0).symm : (op x0 (op x1 x2)) = (d7 (op x1 x2) (d8 x0))).trans ((e413 x1 x2 (d8 x0)) : (d7 (op x1 x2) (d8 x0)) = (d1 (d8 x0) x1 x2)))
  have e609 : ∀ (x0 x1 : M), (op (d9 x0) x1) = (d7 x1 x0) := fun x0 x1 => (((e486 x1 (d9 x0)).symm : (op (d9 x0) x1) = (d7 x1 (d8 (d9 x0)))).trans ((congrArg (fun (h : M) => (d7 x1 h)) (e490 x0)) : (d7 x1 (d8 (d9 x0))) = (d7 x1 x0)))
  have e644 : ∀ (x0 x1 : M), (d10 x0 (d7 x0 x1)) = (d9 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d10 x0 h)) (e609 x1 x0).symm) : (d10 x0 (d7 x0 x1)) = (d10 x0 (op (d9 x1) x0))).trans ((e563 x0 (d9 x1)) : (d10 x0 (op (d9 x1) x0)) = (d9 x1)))
  have e660 : ∀ (x0 x1 x2 : M), (d10 (op x0 x1) (d1 x2 x0 x1)) = (d9 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d10 (op x0 x1) h)) (e413 x0 x1 x2).symm) : (d10 (op x0 x1) (d1 x2 x0 x1)) = (d10 (op x0 x1) (d7 (op x0 x1) x2))).trans ((e644 (op x0 x1) x2) : (d10 (op x0 x1) (d7 (op x0 x1) x2)) = (d9 x2)))
  have e1193 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 (d8 (d1 x0 x1 x2)) x0 x3) x0) (d9 x0)) = x3 := fun x0 x1 x2 x3 => (((((((congrArg (fun (h : M) => (op (op (d1 (d8 (d1 x0 x1 x2)) x0 x3) x0) h)) (e489 x0).symm) : (op (op (d1 (d8 (d1 x0 x1 x2)) x0 x3) x0) (d9 x0)) = (op (op (d1 (d8 (d1 x0 x1 x2)) x0 x3) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (op h x0) (op x0 x0))) (e608 (d1 x0 x1 x2) x0 x3).symm) : (op (op (d1 (d8 (d1 x0 x1 x2)) x0 x3) x0) (op x0 x0)) = (op (op (op (d1 x0 x1 x2) (op x0 x3)) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (op (op h (op x0 x3)) x0) (op x0 x0))) (e413 x1 x2 x0).symm) : (op (op (op (d1 x0 x1 x2) (op x0 x3)) x0) (op x0 x0)) = (op (op (op (d7 (op x1 x2) x0) (op x0 x3)) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (op (op h (op x0 x3)) x0) (op x0 x0))) (e609 x0 (op x1 x2)).symm) : (op (op (op (d7 (op x1 x2) x0) (op x0 x3)) x0) (op x0 x0)) = (op (op (op (op (d9 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (op (op (op h (op x1 x2)) (op x0 x3)) x0) (op x0 x0))) (e489 x0).symm) : (op (op (op (op (d9 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)))).trans ((e6 x0 x1 x2 x3) : (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = x3))
  have e1196 : ∀ (x0 x1 x2 x4 : M), (d1 (d8 (d1 x0 x1 x2)) x0 (op (op x4 x0) (d9 x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op h x0) (d9 x0))) (fun (h : M) => ⟨(d1 (d8 (d1 x0 x1 x2)) x0 h), (e1193 x0 x1 x2 h)⟩) (d1 (d8 (d1 x0 x1 x2)) x0 (op (op x4 x0) (d9 x0))) x4 (e1193 x0 x1 x2 (op (op x4 x0) (d9 x0)))
  have e1197 : ∀ (x0 x1 x2 x3 : M), (d1 (d8 (d1 x0 x1 x2)) x0 (op (op x3 x0) (d9 x0))) = x3 := fun x0 x1 x2 x3 => ((e1196 x0 x1 x2 x3) : (d1 (d8 (d1 x0 x1 x2)) x0 (op (op x3 x0) (d9 x0))) = x3)
  have e1318 : ∀ (x0 x1 x2 : M), (d1 (d8 (d1 x0 x1 x2)) x0 (d9 (d9 x0))) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 (d8 (d1 x0 x1 x2)) x0 h)) (e489 (d9 x0)).symm) : (d1 (d8 (d1 x0 x1 x2)) x0 (d9 (d9 x0))) = (d1 (d8 (d1 x0 x1 x2)) x0 (op (d9 x0) (d9 x0)))).trans ((congrArg (fun (h : M) => (d1 (d8 (d1 x0 x1 x2)) x0 (op h (d9 x0)))) (e489 x0).symm) : (d1 (d8 (d1 x0 x1 x2)) x0 (op (d9 x0) (d9 x0))) = (d1 (d8 (d1 x0 x1 x2)) x0 (op (op x0 x0) (d9 x0))))).trans ((e1197 x0 x1 x2 x0) : (d1 (d8 (d1 x0 x1 x2)) x0 (op (op x0 x0) (d9 x0))) = x0))
  have e1357 : ∀ (x0 x1 : M), (d1 (d8 (d7 x0 x1)) x1 (d9 (d9 x1))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 (d8 h) x1 (d9 (d9 x1)))) (e406 x1 x0).symm) : (d1 (d8 (d7 x0 x1)) x1 (d9 (d9 x1))) = (d1 (d8 (d3 x1 x0)) x1 (d9 (d9 x1)))).trans ((congrArg (fun (h : M) => (d1 (d8 h) x1 (d9 (d9 x1)))) (e127 x1 x0 x0).symm) : (d1 (d8 (d3 x1 x0)) x1 (d9 (d9 x1))) = (d1 (d8 (d1 x1 x0 (i1 x0 x0))) x1 (d9 (d9 x1))))).trans ((e1318 x1 x0 (i1 x0 x0)) : (d1 (d8 (d1 x1 x0 (i1 x0 x0))) x1 (d9 (d9 x1))) = x1))
  have e1392 : ∀ (x0 x1 : M), (d1 (d8 x0) x1 (d9 (d9 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d8 h) x1 (d9 (d9 x1)))) (e397 x1 x0).symm) : (d1 (d8 x0) x1 (d9 (d9 x1))) = (d1 (d8 (d7 (d5 x1 x0) x1)) x1 (d9 (d9 x1)))).trans ((e1357 (d5 x1 x0) x1) : (d1 (d8 (d7 (d5 x1 x0) x1)) x1 (d9 (d9 x1))) = x1))
  have e1430 : ∀ (x0 x1 : M), (d10 (op x0 (d9 (d9 x0))) x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d10 (op x0 (d9 (d9 x0))) h)) (e1392 x1 x0).symm) : (d10 (op x0 (d9 (d9 x0))) x0) = (d10 (op x0 (d9 (d9 x0))) (d1 (d8 x1) x0 (d9 (d9 x0))))).trans ((e660 x0 (d9 (d9 x0)) (d8 x1)) : (d10 (op x0 (d9 (d9 x0))) (d1 (d8 x1) x0 (d9 (d9 x0)))) = (d9 (d8 x1)))).trans ((e491 x1) : (d9 (d8 x1)) = x1))
  intro ua ub
  exact (e1430 ua ua).symm.trans (e1430 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x3)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

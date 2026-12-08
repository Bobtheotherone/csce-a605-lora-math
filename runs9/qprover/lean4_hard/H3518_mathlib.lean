import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 (op x0 x1)) x0)) x2)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 (op x0 x1)) x0)) x2)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 (op x1 x0)) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 (op x1 x0)) x1)) x2)) x2) = x1)
    have s2_4 : (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901) := (hyp : (op (op c900 (op c900 c910)) c900) = (op (op c901 (op c901 c910)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c910 (op (op c900 (op c900 c910)) c900)) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 h) c900)) c900)) s2_4) : (op (op c910 (op (op c910 (op (op c900 (op c900 c910)) c900)) c900)) c900) = (op (op c910 (op (op c910 (op (op c901 (op c901 c910)) c901)) c900)) c900))).trans ((s2_3 c910 c901 c900) : (op (op c910 (op (op c910 (op (op c901 (op c901 c910)) c901)) c900)) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (i1 x2 x1) x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 x1)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x0 x1)) x0) x1) x0 (e2 x1 (op (op x0 (op x0 x1)) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 (op x1 x0)) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 (op x1 x0)) x1)) x2)) x2) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1)) = x0)
    have s4_8 : (op (op c910 c900) c910) = (op (op c910 c901) c910) := (hyp : (op (op c910 c900) c910) = (op (op c910 c901) c910))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x2) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x2)) (s4_6 x1 x0).symm) : (op (op x0 (op (op x0 x1) x2)) x2) = (op (op x0 (op (op x0 (op (op (i1 x1 x0) (op (i1 x1 x0) x0)) (i1 x1 x0))) x2)) x2)).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op (op (i1 x1 x0) (op (i1 x1 x0) x0)) (i1 x1 x0))) x2)) x2) = (i1 x1 x0)))
    have s4_14 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_12 c910 c900 c910).symm : (i1 c900 c910) = (op (op c910 (op (op c910 c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s4_8) : (op (op c910 (op (op c910 c900) c910)) c910) = (op (op c910 (op (op c910 c901) c910)) c910))).trans ((s4_12 c910 c901 c910) : (op (op c910 (op (op c910 c901) c910)) c910) = (i1 c901 c910)))
    have s4_20 : c900 = c901 := ((((((s4_6 c900 c910).symm : c900 = (op (op (i1 c900 c910) (op (i1 c900 c910) c910)) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op h (op (i1 c900 c910) c910)) (i1 c900 c910))) s4_14) : (op (op (i1 c900 c910) (op (i1 c900 c910) c910)) (i1 c900 c910)) = (op (op (i1 c901 c910) (op (i1 c900 c910) c910)) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) (op h c910)) (i1 c900 c910))) s4_14) : (op (op (i1 c901 c910) (op (i1 c900 c910) c910)) (i1 c900 c910)) = (op (op (i1 c901 c910) (op (i1 c901 c910) c910)) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) (op (i1 c901 c910) c910)) h)) s4_14) : (op (op (i1 c901 c910) (op (i1 c901 c910) c910)) (i1 c900 c910)) = (op (op (i1 c901 c910) (op (i1 c901 c910) c910)) (i1 c901 c910)))).trans ((s4_6 c901 c910) : (op (op (i1 c901 c910) (op (i1 c901 c910) c910)) (i1 c901 c910)) = c901))
    exact (s4_20 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 (op x1 x0)) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 (op x1 x0)) x1)) x2)) x2) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 x1)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x0 x1)) x0) x1) = x0)
  have e9 : ∀ (x0 x1 : M), (op (op x0 (i2 x1 x0)) x0) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 (i2 x1 x0)) x0) = x1)
  have e11 : ∀ (x0 x2 : M), (op x0 (i2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (i2 h x0)), (e9 x0 h)⟩) (op x0 (i2 (op x2 x0) x0)) x2 (e9 x0 (op x2 x0))
  have e12 : ∀ (x0 x1 : M), (op x0 (i2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e11 x0 x1) : (op x0 (i2 (op x1 x0) x0)) = x1)
  have e17 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (i1 x2 x1) x1)) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h (op h x1)) h), (e8 h x1)⟩) (op (op (i1 x2 x1) (op (i1 x2 x1) x1)) (i1 x2 x1)) x2 (e8 (i1 x2 x1) x1)
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (op x0 (op x0 x1)) x0) = (d1 x0 x1))
  have e21 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e18 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1))).trans ((e17 x1 x0) : (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1)) = x0))
  have e23 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) (i2 (op x1 x0) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (op x0 h) x0) (i2 (op x1 x0) x0))) (e12 x0 x1).symm) : (i1 (op (op x0 x1) x0) (i2 (op x1 x0) x0)) = (i1 (op (op x0 (op x0 (i2 (op x1 x0) x0))) x0) (i2 (op x1 x0) x0))).trans ((e8 x0 (i2 (op x1 x0) x0)) : (i1 (op (op x0 (op x0 (i2 (op x1 x0) x0))) x0) (i2 (op x1 x0) x0)) = x0))
  have e35 : ∀ (x0 x1 : M), (i1 x0 (i2 (op (i2 x0 x1) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i2 (op (i2 x0 x1) x1) x1))) (e9 x1 x0).symm) : (i1 x0 (i2 (op (i2 x0 x1) x1) x1)) = (i1 (op (op x1 (i2 x0 x1)) x1) (i2 (op (i2 x0 x1) x1) x1))).trans ((e23 x1 (i2 x0 x1)) : (i1 (op (op x1 (i2 x0 x1)) x1) (i2 (op (i2 x0 x1) x1) x1)) = x1))
  have e43 : ∀ (x0 x1 : M), (d1 x0 (i2 (op (i2 x1 x0) x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i2 (op (i2 x1 x0) x0) x0))) (e35 x1 x0).symm) : (d1 x0 (i2 (op (i2 x1 x0) x0) x0)) = (d1 (i1 x1 (i2 (op (i2 x1 x0) x0) x0)) (i2 (op (i2 x1 x0) x0) x0))).trans ((e21 x1 (i2 (op (i2 x1 x0) x0) x0)) : (d1 (i1 x1 (i2 (op (i2 x1 x0) x0) x0)) (i2 (op (i2 x1 x0) x0) x0)) = x1))
  have e44 : ∀ (x0 x2 : M), (i2 (op (i2 (d1 x0 x2) x0) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(i2 (op (i2 h x0) x0) x0), (e43 x0 h)⟩) (i2 (op (i2 (d1 x0 x2) x0) x0) x0) x2 (e43 x0 (d1 x0 x2))
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (op (i2 x0 x1) x1) x1) := ⟨fun x0 x1 => (i2 (op (i2 x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e45 (d1 x0 x1) x0) : (d2 (d1 x0 x1) x0) = (i2 (op (i2 (d1 x0 x1) x0) x0) x0)).trans ((e44 x0 x1) : (i2 (op (i2 (d1 x0 x1) x0) x0) x0) = x1))
  have e108 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (d1 x1 x0)) x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x2)) (e19 x1 x0).symm) : (op (op x0 (op (op x0 (d1 x1 x0)) x2)) x2) = (op (op x0 (op (op x0 (op (op x1 (op x1 x0)) x1)) x2)) x2)).trans ((e6 x0 x1 x2) : (op (op x0 (op (op x0 (op (op x1 (op x1 x0)) x1)) x2)) x2) = x1))
  have e109 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 (d1 (op x3 x2) x0)) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (op (op x0 (d1 h x0)) x2)), (e108 x0 h x2)⟩) (op x0 (op (op x0 (d1 (op x3 x2) x0)) x2)) x3 (e108 x0 (op x3 x2) x2)
  obtain ⟨d3, e110⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op x0 (d1 x0 x0)) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 (d1 x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e112 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e110 x0 x1)) : (op (d3 x0 x1) x1) = (op (op x0 (op (op x0 (d1 x0 x0)) x1)) x1)).trans ((e108 x0 x0 x1) : (op (op x0 (op (op x0 (d1 x0 x0)) x1)) x1) = x0))
  have e113 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e110 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (op x0 x1) (op (op (op x0 x1) (d1 (op x0 x1) (op x0 x1))) x1))).trans ((e109 (op x0 x1) x1 x0) : (op (op x0 x1) (op (op (op x0 x1) (d1 (op x0 x1) (op x0 x1))) x1)) = x0))
  obtain ⟨d4, e116⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (op (op x1 (d1 x0 x1)) x2) := ⟨fun x0 x1 x2 => (op (op x1 (d1 x0 x1)) x2), fun x0 x1 x2 => rfl⟩
  have e117 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0)) x2) = (d4 x1 x0 x2) := fun x0 x1 x2 => ((e116 x1 x0 x2).symm : (op (op x0 (d1 x1 x0)) x2) = (d4 x1 x0 x2))
  have e118 : ∀ (x0 x1 x2 : M), (op (op x0 (d4 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e116 x1 x0 x2)) : (op (op x0 (d4 x1 x0 x2)) x2) = (op (op x0 (op (op x0 (d1 x1 x0)) x2)) x2)).trans ((e108 x0 x1 x2) : (op (op x0 (op (op x0 (d1 x1 x0)) x2)) x2) = x1))
  have e121 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x0 (op x3 x2)) x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op h x2)) x2)) (fun (h : M) => ⟨(op x0 (d1 h x0)), (e108 x0 h x2)⟩) (op x0 (d1 (op (op x0 (op x3 x2)) x2) x0)) x3 (e108 x0 (op (op x0 (op x3 x2)) x2) x2)
  have e122 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x0 (op x1 x2)) x2) x0)) = x1 := fun x0 x1 x2 => ((e121 x0 x2 x1) : (op x0 (d1 (op (op x0 (op x1 x2)) x2) x0)) = x1)
  have e158 : ∀ (x0 x2 x3 : M), (op x0 (d4 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (d4 h x0 x2)), (e118 x0 h x2)⟩) (op x0 (d4 (op x3 x2) x0 x2)) x3 (e118 x0 (op x3 x2) x2)
  have e159 : ∀ (x0 x1 x2 : M), (op x0 (d4 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e158 x0 x2 x1) : (op x0 (d4 (op x1 x2) x0 x2)) = x1)
  have e172 : ∀ (x0 x1 x2 : M), (op x0 (d4 x1 x0 x2)) = (d3 x1 x2) := fun x0 x1 x2 => (((e113 (op x0 (d4 x1 x0 x2)) x2).symm : (op x0 (d4 x1 x0 x2)) = (d3 (op (op x0 (d4 x1 x0 x2)) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e118 x0 x1 x2)) : (d3 (op (op x0 (d4 x1 x0 x2)) x2) x2) = (d3 x1 x2)))
  have e228 : ∀ (x0 x1 x2 : M), (d3 x0 (d4 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (d4 (op x0 x1) x2 x1))) (e159 x2 x0 x1).symm) : (d3 x0 (d4 (op x0 x1) x2 x1)) = (d3 (op x2 (d4 (op x0 x1) x2 x1)) (d4 (op x0 x1) x2 x1))).trans ((e113 x2 (d4 (op x0 x1) x2 x1)) : (d3 (op x2 (d4 (op x0 x1) x2 x1)) (d4 (op x0 x1) x2 x1)) = x2))
  obtain ⟨d5, e251⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e253 : ∀ (x0 x1 : M), (op x0 (d1 (d5 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 h x0))) (e251 x1 x0)) : (op x0 (d1 (d5 x1 x0) x0)) = (op x0 (d1 (op (op x0 (op x1 x1)) x1) x0))).trans ((e122 x0 x1 x1) : (op x0 (d1 (op (op x0 (op x1 x1)) x1) x0)) = x1))
  have e298 : ∀ (x0 x1 : M), (d3 x0 (d1 (d5 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d1 (d5 x0 x1) x1))) (e253 x1 x0).symm) : (d3 x0 (d1 (d5 x0 x1) x1)) = (d3 (op x1 (d1 (d5 x0 x1) x1)) (d1 (d5 x0 x1) x1))).trans ((e113 x1 (d1 (d5 x0 x1) x1)) : (d3 (op x1 (d1 (d5 x0 x1) x1)) (d1 (d5 x0 x1) x1)) = x1))
  have e302 : ∀ (x0 x1 x2 : M), (d4 (d5 x0 x1) x1 x2) = (op x0 x2) := fun x0 x1 x2 => (((e117 x1 (d5 x0 x1) x2).symm : (d4 (d5 x0 x1) x1 x2) = (op (op x1 (d1 (d5 x0 x1) x1)) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e253 x1 x0)) : (op (op x1 (d1 (d5 x0 x1) x1)) x2) = (op x0 x2)))
  have e437 : ∀ (x0 x1 x2 : M), (d3 (d3 x0 x1) (d4 x0 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (d4 x0 x2 x1))) (e172 x2 x0 x1).symm) : (d3 (d3 x0 x1) (d4 x0 x2 x1)) = (d3 (op x2 (d4 x0 x2 x1)) (d4 x0 x2 x1))).trans ((e113 x2 (d4 x0 x2 x1)) : (d3 (op x2 (d4 x0 x2 x1)) (d4 x0 x2 x1)) = x2))
  have e469 : ∀ (x0 x1 x3 : M), (d4 (op x0 x1) (d3 x0 x3) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 x0 h)) (fun (h : M) => ⟨(d4 (op x0 x1) h x1), (e228 x0 x1 h)⟩) (d4 (op x0 x1) (d3 x0 x3) x1) x3 (e228 x0 x1 (d3 x0 x3))
  obtain ⟨d6, e470⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d4 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d4 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e472 : ∀ (x0 x1 : M), (d3 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 x0 h)) (e470 x1 x0)) : (d3 x0 (d6 x1 x0)) = (d3 x0 (d4 (op x0 x1) x1 x1))).trans ((e228 x0 x1 x1) : (d3 x0 (d4 (op x0 x1) x1 x1)) = x1))
  have e473 : ∀ (x0 x1 : M), (d6 (d3 x0 x1) x0) = x1 := fun x0 x1 => (((e470 (d3 x0 x1) x0) : (d6 (d3 x0 x1) x0) = (d4 (op x0 (d3 x0 x1)) (d3 x0 x1) (d3 x0 x1))).trans ((e469 x0 (d3 x0 x1) x1) : (d4 (op x0 (d3 x0 x1)) (d3 x0 x1) (d3 x0 x1)) = x1))
  have e490 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = (d6 x1 x0) := fun x0 x1 => (((e473 x0 (d1 (d5 x0 x1) x1)).symm : (d1 (d5 x0 x1) x1) = (d6 (d3 x0 (d1 (d5 x0 x1) x1)) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e298 x0 x1)) : (d6 (d3 x0 (d1 (d5 x0 x1) x1)) x0) = (d6 x1 x0)))
  have e523 : ∀ (x0 x1 : M), (d2 (d6 x0 x1) (d5 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d5 x1 x0))) (e490 x1 x0).symm) : (d2 (d6 x0 x1) (d5 x1 x0)) = (d2 (d1 (d5 x1 x0) x0) (d5 x1 x0))).trans ((e48 (d5 x1 x0) x0) : (d2 (d1 (d5 x1 x0) x0) (d5 x1 x0)) = x0))
  have e529 : ∀ (x0 x1 : M), (d2 x0 (d5 x1 (d3 x1 x0))) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d5 x1 (d3 x1 x0)))) (e473 x1 x0).symm) : (d2 x0 (d5 x1 (d3 x1 x0))) = (d2 (d6 (d3 x1 x0) x1) (d5 x1 (d3 x1 x0)))).trans ((e523 (d3 x1 x0) x1) : (d2 (d6 (d3 x1 x0) x1) (d5 x1 (d3 x1 x0))) = (d3 x1 x0)))
  have e548 : ∀ (x0 x1 x2 : M), (d3 (d3 (d5 x0 x1) x2) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d3 (d5 x0 x1) x2) h)) (e302 x0 x1 x2).symm) : (d3 (d3 (d5 x0 x1) x2) (op x0 x2)) = (d3 (d3 (d5 x0 x1) x2) (d4 (d5 x0 x1) x1 x2))).trans ((e437 (d5 x0 x1) x2 x1) : (d3 (d3 (d5 x0 x1) x2) (d4 (d5 x0 x1) x1 x2)) = x1))
  have e957 : ∀ (x0 x2 x3 : M), (d5 x0 (d3 (d3 x3 x2) (op x0 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d3 (d3 h x2) (op x0 x2))) (fun (h : M) => ⟨(d5 x0 h), (e548 x0 h x2)⟩) (d5 x0 (d3 (d3 x3 x2) (op x0 x2))) x3 (e548 x0 (d3 (d3 x3 x2) (op x0 x2)) x2)
  have e958 : ∀ (x0 x1 x2 : M), (d5 x0 (d3 (d3 x1 x2) (op x0 x2))) = x1 := fun x0 x1 x2 => ((e957 x0 x2 x1) : (d5 x0 (d3 (d3 x1 x2) (op x0 x2))) = x1)
  have e1003 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x0) = (d2 x0 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (d3 (d3 x0 x1) h)) (e112 x0 x1).symm) : (d3 (d3 x0 x1) x0) = (d3 (d3 x0 x1) (op (d3 x0 x1) x1))).trans ((e529 (op (d3 x0 x1) x1) (d3 x0 x1)).symm : (d3 (d3 x0 x1) (op (d3 x0 x1) x1)) = (d2 (op (d3 x0 x1) x1) (d5 (d3 x0 x1) (d3 (d3 x0 x1) (op (d3 x0 x1) x1)))))).trans ((congrArg (fun (h : M) => (d2 (op (d3 x0 x1) x1) h)) (e958 (d3 x0 x1) x0 x1)) : (d2 (op (d3 x0 x1) x1) (d5 (d3 x0 x1) (d3 (d3 x0 x1) (op (d3 x0 x1) x1)))) = (d2 (op (d3 x0 x1) x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e112 x0 x1)) : (d2 (op (d3 x0 x1) x1) x0) = (d2 x0 x0)))
  have e1045 : ∀ (x0 x1 : M), (d2 x0 x0) = (d3 x1 x0) := fun x0 x1 => (((e1003 x0 (d6 x1 x0)).symm : (d2 x0 x0) = (d3 (d3 x0 (d6 x1 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e472 x0 x1)) : (d3 (d3 x0 (d6 x1 x0)) x0) = (d3 x1 x0)))
  have e1069 : ∀ (x0 x1 : M), (op (d2 x0 x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e1045 x0 x1)) : (op (d2 x0 x0) x0) = (op (d3 x1 x0) x0)).trans ((e112 x1 x0) : (op (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e1069 ua ua).symm.trans (e1069 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 (op x0 x1)) x0)) x2)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

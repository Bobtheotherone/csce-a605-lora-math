import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x0 x3))) (op x1 x0)) (op x1 x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x0 x3))) (op x1 x0)) (op x1 x1)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x3))) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x1 (op x2 x3))) (op x0 x2)) (op x0 x0)) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) (op x0 x0)) x0)) (s2_3 (op x2 x0) x0 x1 x0).symm) : (op (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) x0) = (op (op (op (op x0 (op (op (op (op (op x2 x0) (op x0 (op x1 x0))) (op (op x2 x0) x1)) (op (op x2 x0) (op x2 x0))) (op x2 x0))) (op x0 x2)) (op x0 x0)) x0)).trans ((s2_3 x0 (op (op (op (op x2 x0) (op x0 (op x1 x0))) (op (op x2 x0) x1)) (op (op x2 x0) (op x2 x0))) x2 x0) : (op (op (op (op x0 (op (op (op (op (op x2 x0) (op x0 (op x1 x0))) (op (op x2 x0) x1)) (op (op x2 x0) (op x2 x0))) (op x2 x0))) (op x0 x2)) (op x0 x0)) x0) = x2))
    have s2_7 : c900 = c901 := ((((s2_6 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op c910 c900)) (op c910 c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) h) (op c910 c910)) c910)) s2_4) : (op (op (op (op c910 c900) (op c910 c900)) (op c910 c910)) c910) = (op (op (op (op c910 c900) (op c910 c901)) (op c910 c910)) c910))).trans ((s2_6 c910 c900 c901) : (op (op (op (op c910 c900) (op c910 c901)) (op c910 c910)) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x3))) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x1 (op x2 x3))) (op x0 x2)) (op x0 x0)) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) (op x0 x0)) x0)) (s4_5 (op x2 x0) x0 x1 x0).symm) : (op (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) x0) = (op (op (op (op x0 (op (op (op (op (op x2 x0) (op x0 (op x1 x0))) (op (op x2 x0) x1)) (op (op x2 x0) (op x2 x0))) (op x2 x0))) (op x0 x2)) (op x0 x0)) x0)).trans ((s4_5 x0 (op (op (op (op x2 x0) (op x0 (op x1 x0))) (op (op x2 x0) x1)) (op (op x2 x0) (op x2 x0))) x2 x0) : (op (op (op (op x0 (op (op (op (op (op x2 x0) (op x0 (op x1 x0))) (op (op x2 x0) x1)) (op (op x2 x0) (op x2 x0))) (op x2 x0))) (op x0 x2)) (op x0 x0)) x0) = x2))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op x1 x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) (op x1 x1)) x1)) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 x2)) (op x1 x1)) x1) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) (op x1 x1)) x1)).trans ((s4_15 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) (op x1 x1)) x1) = x2))
    have s4_24 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) x1)) (s4_16 x0 (op x1 x2) x0).symm) : (op (op x0 (op x1 x1)) x1) = (op (op (op (op (op x0 (op (op x1 x2) x0)) (op (op x1 x2) (op x1 x2))) (op x1 x2)) (op x1 x1)) x1)).trans ((s4_16 (op (op x0 (op (op x1 x2) x0)) (op (op x1 x2) (op x1 x2))) x1 x2) : (op (op (op (op (op x0 (op (op x1 x2) x0)) (op (op x1 x2) (op x1 x2))) (op x1 x2)) (op x1 x1)) x1) = x2))
    exact (((s4_24 c900 c900 c900).symm : c900 = (op (op c900 (op c900 c900)) c900)).trans ((s4_24 c900 c900 c901) : (op (op c900 (op c900 c900)) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i2 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op x0 (op x1 x2)) x1 x2) x0 (e4 x1 x2 (op x0 (op x1 x2)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x3))) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x1 (op x2 x3))) (op x0 x2)) (op x0 x0)) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (i2 x0 x1 x2) (op x1 x2)) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op x0 (op x1 x2)) x1 x2) = x0)
  have e69 : ∀ (x0 x1 x3 x4 : M), (op (op x0 (op x1 (op (op (op x4 (op x0 x0)) x0) x3))) (op x0 (op (op x4 (op x0 x0)) x0))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x0 x0)) x0)) (fun (h : M) => ⟨(op (op x0 (op x1 (op h x3))) (op x0 h)), (e6 x0 x1 h x3)⟩) (op (op x0 (op x1 (op (op (op x4 (op x0 x0)) x0) x3))) (op x0 (op (op x4 (op x0 x0)) x0))) x4 (e6 x0 x1 (op (op x4 (op x0 x0)) x0) x3)
  obtain ⟨d2, e70⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x0 x0))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e72 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) x1)) (e70 x0 x1)) : (op (op (d2 x0 x1) (op x1 x1)) x1) = (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) (op x1 x1)) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) (op x1 x1)) x1) = x0))
  have e73 : ∀ (x0 x1 : M), (d2 (op (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => (((e70 (op (op x0 (op x1 x1)) x1) x1) : (d2 (op (op x0 (op x1 x1)) x1) x1) = (op (op x1 (op (op (op x0 (op x1 x1)) x1) (op (op (op x0 (op x1 x1)) x1) (op (op x0 (op x1 x1)) x1)))) (op x1 (op (op x0 (op x1 x1)) x1)))).trans ((e69 x1 (op (op x0 (op x1 x1)) x1) (op (op x0 (op x1 x1)) x1) x0) : (op (op x1 (op (op (op x0 (op x1 x1)) x1) (op (op (op x0 (op x1 x1)) x1) (op (op x0 (op x1 x1)) x1)))) (op x1 (op (op x0 (op x1 x1)) x1))) = x0))
  have e79 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) (op x0 x0)) x0)) (e9 x1 x2 x0).symm) : (op (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) x0) = (op (op (op (op x0 (op (i2 x1 x2 x0) (op x2 x0))) (op x0 x2)) (op x0 x0)) x0)).trans ((e6 x0 (i2 x1 x2 x0) x2 x0) : (op (op (op (op x0 (op (i2 x1 x2 x0) (op x2 x0))) (op x0 x2)) (op x0 x0)) x0) = x2))
  have e93 : ∀ (x0 x1 : M), (i1 x0 (op (d2 x0 x1) (op x1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (d2 x0 x1) (op x1 x1)))) (e72 x0 x1).symm) : (i1 x0 (op (d2 x0 x1) (op x1 x1))) = (i1 (op (op (d2 x0 x1) (op x1 x1)) x1) (op (d2 x0 x1) (op x1 x1)))).trans ((e8 (op (d2 x0 x1) (op x1 x1)) x1) : (i1 (op (op (d2 x0 x1) (op x1 x1)) x1) (op (d2 x0 x1) (op x1 x1))) = x1))
  obtain ⟨d3, e103⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e105 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e103 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 (op x1 x1)) x1) x1)).trans ((e73 x0 x1) : (d2 (op (op x0 (op x1 x1)) x1) x1) = x0))
  obtain ⟨d4, e152⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d2 x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (op (d2 x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e153 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = (d4 x1 x0) := fun x0 x1 => ((e152 x1 x0).symm : (op (d2 x0 x1) (op x1 x1)) = (d4 x1 x0))
  have e154 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e152 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (op (d2 x0 x1) (op x1 x1)))).trans ((e93 x0 x1) : (i1 x0 (op (d2 x0 x1) (op x1 x1))) = x1))
  have e157 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e154 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i1 x1 (d4 x0 x1)))).trans ((e7 (d4 x0 x1) x1) : (op (d4 x0 x1) (i1 x1 (d4 x0 x1))) = x1))
  have e169 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d4 x1 (d3 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e105 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d2 (d3 x0 x1) x1) (op x1 x1))).trans ((e153 (d3 x0 x1) x1) : (op (d2 (d3 x0 x1) x1) (op x1 x1)) = (d4 x1 (d3 x0 x1))))
  obtain ⟨d6, e339⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (i2 (d2 x1 x0) x0 x1) := ⟨fun x0 x1 => (i2 (d2 x1 x0) x0 x1), fun x0 x1 => rfl⟩
  have e340 : ∀ (x0 x1 : M), (i2 (d2 x0 x1) x1 x0) = (d6 x1 x0) := fun x0 x1 => ((e339 x1 x0).symm : (i2 (d2 x0 x1) x1 x0) = (d6 x1 x0))
  have e367 : ∀ (x0 x1 : M), (i2 x0 x1 (d3 x0 x1)) = (d6 x1 (d3 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1 (d3 x0 x1))) (e105 x0 x1).symm) : (i2 x0 x1 (d3 x0 x1)) = (i2 (d2 (d3 x0 x1) x1) x1 (d3 x0 x1))).trans ((e340 (d3 x0 x1) x1) : (i2 (d2 (d3 x0 x1) x1) x1 (d3 x0 x1)) = (d6 x1 (d3 x0 x1))))
  obtain ⟨d8, e482⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (op x0 (i1 (d6 x0 x1) x0)) := ⟨fun x0 x1 => (op x0 (i1 (d6 x0 x1) x0)), fun x0 x1 => rfl⟩
  have e483 : ∀ (x0 x1 : M), (d6 x0 x1) = (d8 x0 x1) := fun x0 x1 => (((e7 x0 (d6 x0 x1)).symm : (d6 x0 x1) = (op x0 (i1 (d6 x0 x1) x0))).trans ((e482 x0 x1).symm : (op x0 (i1 (d6 x0 x1) x0)) = (d8 x0 x1)))
  have e645 : ∀ (x0 x1 : M), (i2 x0 x1 (d3 x0 x1)) = (d8 x1 (d3 x0 x1)) := fun x0 x1 => (((e367 x0 x1) : (i2 x0 x1 (d3 x0 x1)) = (d6 x1 (d3 x0 x1))).trans ((e483 x1 (d3 x0 x1)) : (d6 x1 (d3 x0 x1)) = (d8 x1 (d3 x0 x1))))
  have e1397 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((((e157 x0 (d3 (op (op x0 x1) (op x0 x2)) x0)).symm : (d3 (op (op x0 x1) (op x0 x2)) x0) = (op (d4 x0 (d3 (op (op x0 x1) (op x0 x2)) x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e169 (op (op x0 x1) (op x0 x2)) x0).symm) : (op (d4 x0 (d3 (op (op x0 x1) (op x0 x2)) x0)) x0) = (op (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) x0))).trans ((e79 x0 x1 x2) : (op (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) x0) = x2))
  have e1429 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d8 x0 x2) := fun x0 x1 x2 => (((((e10 (op x0 x1) x0 x2).symm : (op x0 x1) = (i2 (op (op x0 x1) (op x0 x2)) x0 x2)).trans ((congrArg (fun (h : M) => (i2 (op (op x0 x1) (op x0 x2)) x0 h)) (e1397 x0 x1 x2).symm) : (i2 (op (op x0 x1) (op x0 x2)) x0 x2) = (i2 (op (op x0 x1) (op x0 x2)) x0 (d3 (op (op x0 x1) (op x0 x2)) x0)))).trans ((e645 (op (op x0 x1) (op x0 x2)) x0) : (i2 (op (op x0 x1) (op x0 x2)) x0 (d3 (op (op x0 x1) (op x0 x2)) x0)) = (d8 x0 (d3 (op (op x0 x1) (op x0 x2)) x0)))).trans ((congrArg (fun (h : M) => (d8 x0 h)) (e1397 x0 x1 x2)) : (d8 x0 (d3 (op (op x0 x1) (op x0 x2)) x0)) = (d8 x0 x2)))
  have e1541 : ∀ (x0 x1 x2 : M), (d8 x0 x1) = x2 := fun x0 x1 x2 => (((e1429 x0 (i1 x2 x0) x1).symm : (d8 x0 x1) = (op x0 (i1 x2 x0))).trans ((e7 x0 x2) : (op x0 (i1 x2 x0)) = x2))
  intro ua ub
  exact (e1541 ua ua ua).symm.trans (e1541 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op (op x2 x0) x3) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op (op x2 x0) x3) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

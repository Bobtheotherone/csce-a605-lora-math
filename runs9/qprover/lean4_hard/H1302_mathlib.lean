import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) (op x0 x0)) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) (op x0 x0)) x1) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 (op c900 c900)) (op c900 c900)) c900) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 (op c900 c900)) h) c900) c900) c900)) s2_4) : (op (op (op (op (op c900 (op c900 c900)) (op c900 c900)) c900) c900) c900) = (op (op (op (op (op c900 (op c900 c900)) (op c901 c901)) c900) c900) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op (op c900 (op c900 c900)) (op c901 c901)) c900) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x2 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) (op x2 x2)) x0) x0) x0)) (s4_5 x0 x0 x1).symm) : (op (op (op (op (op x0 x1) (op x2 x2)) x0) x0) x0) = (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) (op x1 x1)) x0) x0) x0)) (op x2 x2)) x0) x0) x0)).trans ((s4_5 x0 (op (op (op (op x0 (op x0 x0)) (op x1 x1)) x0) x0) x2) : (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) (op x1 x1)) x0) x0) x0)) (op x2 x2)) x0) x0) x0) = x2))
    have s4_14 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) h) x0) x0) x0)) (s4_6 x2).symm) : (op (op (op (op (op x0 x1) x2) x0) x0) x0) = (op (op (op (op (op x0 x1) (op (i1 x2) (i1 x2))) x0) x0) x0)).trans ((s4_12 x0 x1 (i1 x2)) : (op (op (op (op (op x0 x1) (op (i1 x2) (i1 x2))) x0) x0) x0) = (i1 x2)))
    have s4_15 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) (i1 x0)) (i1 x0)) (i1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (i1 x0)) (i1 x0)) (i1 x0))) (s4_6 x0).symm) : (op (op (op (op x0 x1) (i1 x0)) (i1 x0)) (i1 x0)) = (op (op (op (op (op (i1 x0) (i1 x0)) x1) (i1 x0)) (i1 x0)) (i1 x0))).trans ((s4_14 (i1 x0) (i1 x0) x1) : (op (op (op (op (op (i1 x0) (i1 x0)) x1) (i1 x0)) (i1 x0)) (i1 x0)) = (i1 x1)))
    have s4_19 : (i1 c900) = (i1 c901) := ((((s4_15 c910 c900).symm : (i1 c900) = (op (op (op (op c910 c900) (i1 c910)) (i1 c910)) (i1 c910))).trans ((congrArg (fun (h : M) => (op (op (op h (i1 c910)) (i1 c910)) (i1 c910))) s4_8) : (op (op (op (op c910 c900) (i1 c910)) (i1 c910)) (i1 c910)) = (op (op (op (op c910 c901) (i1 c910)) (i1 c910)) (i1 c910)))).trans ((s4_15 c910 c901) : (op (op (op (op c910 c901) (i1 c910)) (i1 c910)) (i1 c910)) = (i1 c901)))
    have s4_24 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_19) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_19) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_24 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) = x2)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_21 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x2 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) (op x2 x2)) x0) x0) x0)) (s6_7 x0 x0 x1).symm) : (op (op (op (op (op x0 x1) (op x2 x2)) x0) x0) x0) = (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) (op x1 x1)) x0) x0) x0)) (op x2 x2)) x0) x0) x0)).trans ((s6_7 x0 (op (op (op (op x0 (op x0 x0)) (op x1 x1)) x0) x0) x2) : (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) (op x1 x1)) x0) x0) x0)) (op x2 x2)) x0) x0) x0) = x2))
    have s6_24 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x1)) x2) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h (op x1 x1)) x2) x2) x2)) (s6_10 x2 x0).symm) : (op (op (op (op x0 (op x1 x1)) x2) x2) x2) = (op (op (op (op (op x2 (i2 x0 x2)) (op x1 x1)) x2) x2) x2)).trans ((s6_21 x2 (i2 x0 x2) x1) : (op (op (op (op (op x2 (i2 x0 x2)) (op x1 x1)) x2) x2) x2) = x1))
    have s6_31 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (s6_24 x0 x0 (op x2 x2)).symm) : (op (op (op x0 x1) x1) x1) = (op (op (op (op (op (op (op x0 (op x0 x0)) (op x2 x2)) (op x2 x2)) (op x2 x2)) x1) x1) x1)).trans ((s6_24 (op (op (op x0 (op x0 x0)) (op x2 x2)) (op x2 x2)) x2 x1) : (op (op (op (op (op (op (op x0 (op x0 x0)) (op x2 x2)) (op x2 x2)) (op x2 x2)) x1) x1) x1) = x2))
    exact (((s6_31 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s6_31 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 (i3 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x1 x0)) x1) x0 (e6 x1 (op x0 (op x1 x0)))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) = x2)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e13 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 (i3 x0 x1))) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 (i3 x0 x1))) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x1 x0)) x1) = x0)
  obtain ⟨d1, e27⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op x0 x1)) (op x0 x0)) x1) x1) := ⟨fun x0 x1 => (op (op (op (op x1 (op x0 x1)) (op x0 x0)) x1) x1), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e27 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op x0 x1)) (op x0 x0)) x1) x1) x1)).trans ((e8 x1 x0 x0) : (op (op (op (op (op x1 (op x0 x1)) (op x0 x0)) x1) x1) x1) = x0))
  have e38 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x0)) (op (op (op (op x3 x0) x0) x0) (op (op (op x3 x0) x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op h x0) x0) x0)) (fun (h : M) => ⟨(op (op x0 (op x1 x0)) (op h h)), (e8 x0 x1 h)⟩) (op (op x0 (op x1 x0)) (op (op (op (op x3 x0) x0) x0) (op (op (op x3 x0) x0) x0))) x3 (e8 x0 x1 (op (op (op x3 x0) x0) x0))
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x0 x1)) (op x0 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) (op x0 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op x1 x1)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op (op x0 (op x1 x0)) (op x1 x1)) = (d3 x1 x0))
  have e42 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x1) x1) x1) = x0 := fun x0 x1 => (((e39 (op (op (op x0 x1) x1) x1) x1) : (d3 (op (op (op x0 x1) x1) x1) x1) = (op (op x1 (op (op (op (op x0 x1) x1) x1) x1)) (op (op (op (op x0 x1) x1) x1) (op (op (op x0 x1) x1) x1)))).trans ((e38 x1 (op (op (op x0 x1) x1) x1) x0) : (op (op x1 (op (op (op (op x0 x1) x1) x1) x1)) (op (op (op (op x0 x1) x1) x1) (op (op (op x0 x1) x1) x1))) = x0))
  have e56 : ∀ (x0 x1 : M), (i3 (op x0 x1) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) (d1 x1 x0))) (e29 x1 x0).symm) : (i3 (op x0 x1) (d1 x1 x0)) = (i3 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0))).trans ((e14 x0 (d1 x1 x0)) : (i3 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0)) = x0))
  have e88 : ∀ (x1 x2 : M), (op (op (op (d3 x2 x1) x1) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(op (op (op h x1) x1) x1), (e42 h x1)⟩) (op (op (op (d3 x2 x1) x1) x1) x1) x2 (e42 (d3 x2 x1) x1)
  obtain ⟨d4, e89⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e92 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e89 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (op (d3 x0 x1) x1) x1) x1)).trans ((e88 x1 x0) : (op (op (op (d3 x0 x1) x1) x1) x1) = x0))
  have e97 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 x2)) = (d3 x2 x0) := fun x0 x1 x2 => (((e42 (op (op x0 (op x1 x0)) (op x2 x2)) x0).symm : (op (op x0 (op x1 x0)) (op x2 x2)) = (d3 (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e8 x0 x1 x2)) : (d3 (op (op (op (op (op x0 (op x1 x0)) (op x2 x2)) x0) x0) x0) x0) = (d3 x2 x0)))
  have e137 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x1 (i3 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e13 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (i3 x0 x1) (op x1 (i3 x0 x1))) (op x1 x1))).trans ((e40 (i3 x0 x1) x1) : (op (op (i3 x0 x1) (op x1 (i3 x0 x1))) (op x1 x1)) = (d3 x1 (i3 x0 x1))))
  have e177 : ∀ (x0 x1 : M), (i3 x0 (d1 (i2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (d1 (i2 x0 x1) x1))) (e11 x1 x0).symm) : (i3 x0 (d1 (i2 x0 x1) x1)) = (i3 (op x1 (i2 x0 x1)) (d1 (i2 x0 x1) x1))).trans ((e56 x1 (i2 x0 x1)) : (i3 (op x1 (i2 x0 x1)) (d1 (i2 x0 x1) x1)) = x1))
  have e280 : ∀ (x0 x1 : M), (d3 x0 (i3 (d1 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => (((e137 (d1 x1 (op x0 x0)) x0).symm : (d3 x0 (i3 (d1 x1 (op x0 x0)) x0)) = (op (d1 x1 (op x0 x0)) (op x0 x0))).trans ((e29 x1 (op x0 x0)) : (op (d1 x1 (op x0 x0)) (op x0 x0)) = x1))
  have e389 : ∀ (x0 x1 : M), (d4 x0 (i3 (d1 x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (i3 (d1 x0 (op x1 x1)) x1))) (e280 x1 x0).symm) : (d4 x0 (i3 (d1 x0 (op x1 x1)) x1)) = (d4 (d3 x1 (i3 (d1 x0 (op x1 x1)) x1)) (i3 (d1 x0 (op x1 x1)) x1))).trans ((e92 x1 (i3 (d1 x0 (op x1 x1)) x1)) : (d4 (d3 x1 (i3 (d1 x0 (op x1 x1)) x1)) (i3 (d1 x0 (op x1 x1)) x1)) = x1))
  have e439 : ∀ (x0 x2 : M), (i3 (d1 x0 (op (d4 x0 x2) (d4 x0 x2))) (d4 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(i3 (d1 x0 (op h h)) h), (e389 x0 h)⟩) (i3 (d1 x0 (op (d4 x0 x2) (d4 x0 x2))) (d4 x0 x2)) x2 (e389 x0 (d4 x0 x2))
  obtain ⟨d5, e440⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (i3 (d1 x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (i3 (d1 x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e443 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e440 (d4 x0 x1) x0) : (d5 (d4 x0 x1) x0) = (i3 (d1 x0 (op (d4 x0 x1) (d4 x0 x1))) (d4 x0 x1))).trans ((e439 x0 x1) : (i3 (d1 x0 (op (d4 x0 x1) (d4 x0 x1))) (d4 x0 x1)) = x1))
  have e461 : ∀ (x0 x1 : M), (d5 x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (d3 x0 x1))) (e92 x0 x1).symm) : (d5 x0 (d3 x0 x1)) = (d5 (d4 (d3 x0 x1) x1) (d3 x0 x1))).trans ((e443 (d3 x0 x1) x1) : (d5 (d4 (d3 x0 x1) x1) (d3 x0 x1)) = x1))
  have e836 : ∀ (x0 x1 x2 : M), (d3 x0 (i3 (op x1 (op x2 x1)) x0)) = (d3 x0 x1) := fun x0 x1 x2 => (((e137 (op x1 (op x2 x1)) x0).symm : (d3 x0 (i3 (op x1 (op x2 x1)) x0)) = (op (op x1 (op x2 x1)) (op x0 x0))).trans ((e97 x1 x2 x0) : (op (op x1 (op x2 x1)) (op x0 x0)) = (d3 x0 x1)))
  have e861 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => ((((e461 x2 (i3 (op x0 (op x1 x0)) x2)).symm : (i3 (op x0 (op x1 x0)) x2) = (d5 x2 (d3 x2 (i3 (op x0 (op x1 x0)) x2)))).trans ((congrArg (fun (h : M) => (d5 x2 h)) (e836 x2 x0 x1)) : (d5 x2 (d3 x2 (i3 (op x0 (op x1 x0)) x2))) = (d5 x2 (d3 x2 x0)))).trans ((e461 x2 x0) : (d5 x2 (d3 x2 x0)) = x0))
  have e896 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e177 (op x1 (op x0 x1)) x0).symm : x0 = (i3 (op x1 (op x0 x1)) (d1 (i2 (op x1 (op x0 x1)) x0) x0))).trans ((e861 x1 x0 (d1 (i2 (op x1 (op x0 x1)) x0) x0)) : (i3 (op x1 (op x0 x1)) (d1 (i2 (op x1 (op x0 x1)) x0) x0)) = x1))
  intro ua ub
  exact (e896 ua ua).symm.trans (e896 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) (op x0 x0)) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

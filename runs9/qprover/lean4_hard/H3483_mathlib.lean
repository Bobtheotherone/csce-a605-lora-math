import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x1 (op x1 x0)) x0) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x1 (op x1 x0)) x0) (op x2 x2))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 (op c910 c900)) c900) = (op (op c910 (op c910 c901)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x0 (op x0 x1)) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x0 (op x0 x1)) x1) (op x2 x2))) = x1)
    have s2_4 : (op (op c910 (op c910 c900)) c900) = (op (op c910 (op c910 c901)) c901) := (hyp : (op (op c910 (op c910 c900)) c900) = (op (op c910 (op c910 c901)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op (op (op c910 (op c910 c900)) c900) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h (op c900 c900)))) s2_4) : (op (op c910 c910) (op (op (op c910 (op c910 c900)) c900) (op c900 c900))) = (op (op c910 c910) (op (op (op c910 (op c910 c901)) c901) (op c900 c900))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op (op (op c910 (op c910 c901)) c901) (op c900 c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (op x1 (i1 x2 x1))) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 x0)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 (op x1 x0)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 (op x1 x0)) x0) x1) x0 (e2 x1 (op (op x1 (op x1 x0)) x0))
  have j4 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x0 (op x0 x1)) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x0 (op x0 x1)) x1) (op x2 x2))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0)) = x1)
    have s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x2 x2))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x2 x2)))) (s4_6 x0 x1).symm) : (op (op x0 x0) (op x1 (op x2 x2))) = (op (op x0 x0) (op (op (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0)) (op x2 x2)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op (op (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0)) (op x2 x2))) = (i1 x1 x0)))
    have s4_20 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_15 x0 c900 c900).symm : (i1 c900 x0) = (op (op x0 x0) (op c900 (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) s4_8) : (op (op x0 x0) (op c900 (op c900 c900))) = (op (op x0 x0) (op c901 (op c901 c901))))).trans ((s4_15 x0 c901 c901) : (op (op x0 x0) (op c901 (op c901 c901))) = (i1 c901 x0)))
    have s4_24 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (op c900 (op c900 (i1 c900 c900))) (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op (op c900 (op c900 h)) (i1 c900 c900))) (s4_20 c900)) : (op (op c900 (op c900 (i1 c900 c900))) (i1 c900 c900)) = (op (op c900 (op c900 (i1 c901 c900))) (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c900 (op c900 (i1 c901 c900))) h)) (s4_20 c900)) : (op (op c900 (op c900 (i1 c901 c900))) (i1 c900 c900)) = (op (op c900 (op c900 (i1 c901 c900))) (i1 c901 c900)))).trans ((s4_6 c900 c901) : (op (op c900 (op c900 (i1 c901 c900))) (i1 c901 c900)) = c901))
    exact (s4_24 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => j4 (i2 (op x0 (op x0 x0))) x0 (e4 (op x0 (op x0 x0)))
  have e8 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x0 (op x0 x1)) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x0 (op x0 x1)) x1) (op x2 x2))) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 x1)) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 (op x0 x1)) x1) x0) = x1)
  have e12 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => ((e5 x0) : (i2 (op x0 (op x0 x0))) = x0)
  have e15 : ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op h (op h h)), (e12 h)⟩) (op (i2 x1) (op (i2 x1) (i2 x1))) x1 (e12 (i2 x1))
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e18 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e16 x0)) : (i2 (d1 x0)) = (i2 (op x0 (op x0 x0)))).trans ((e12 x0) : (i2 (op x0 (op x0 x0))) = x0))
  have e19 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e16 (i2 x0)) : (d1 (i2 x0)) = (op (i2 x0) (op (i2 x0) (i2 x0)))).trans ((e15 x0) : (op (i2 x0) (op (i2 x0) (i2 x0))) = x0))
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (d2 x1 x0) := fun x0 x1 => ((e27 x1 x0).symm : (op (op x0 (op x0 x1)) x1) = (d2 x1 x0))
  have e29 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e27 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op (op x1 (op x1 x0)) x0) x1)).trans ((e10 x1 x0) : (i1 (op (op x1 (op x1 x0)) x0) x1) = x0))
  have e36 : ∀ (x0 : M), (op (d1 x0) x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e17 x0).symm) : (op (d1 x0) x0) = (op (op x0 (op x0 x0)) x0)).trans ((e28 x0 x0) : (op (op x0 (op x0 x0)) x0) = (d2 x0 x0)))
  have e42 : ∀ (x0 : M), (d2 (i2 x0) (i2 x0)) = (op x0 (i2 x0)) := fun x0 => (((e36 (i2 x0)).symm : (d2 (i2 x0) (i2 x0)) = (op (d1 (i2 x0)) (i2 x0))).trans ((congrArg (fun (h : M) => (op h (i2 x0))) (e19 x0)) : (op (d1 (i2 x0)) (i2 x0)) = (op x0 (i2 x0))))
  have e62 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d2 x1 x0) (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x2 x2)))) (e28 x0 x1).symm) : (op (op x0 x0) (op (d2 x1 x0) (op x2 x2))) = (op (op x0 x0) (op (op (op x0 (op x0 x1)) x1) (op x2 x2)))).trans ((e8 x0 x1 x2) : (op (op x0 x0) (op (op (op x0 (op x0 x1)) x1) (op x2 x2))) = x1))
  have e63 : ∀ (x0 x2 x3 : M), (op (d2 (op (op x0 x0) x3) x0) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d2 h x0) (op x2 x2)), (e62 x0 h x2)⟩) (op (d2 (op (op x0 x0) x3) x0) (op x2 x2)) x3 (e62 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d3, e64⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (d2 x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e66 : ∀ (x0 x1 : M), (op (op x0 x0) (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e64 x1 x0)) : (op (op x0 x0) (d3 x1 x0)) = (op (op x0 x0) (op (d2 x1 x0) (op x1 x1)))).trans ((e62 x0 x1 x1) : (op (op x0 x0) (op (d2 x1 x0) (op x1 x1))) = x1))
  have e67 : ∀ (x0 x1 : M), (d3 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e64 (op (op x0 x0) x1) x0) : (d3 (op (op x0 x0) x1) x0) = (op (d2 (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) (op (op x0 x0) x1)))).trans ((e63 x0 (op (op x0 x0) x1) x1) : (op (d2 (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) = x1))
  have e69 : ∀ (x0 x2 x3 : M), (d2 (op (op x0 x0) (op x3 (op x2 x2))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op h (op x2 x2)))) (fun (h : M) => ⟨(d2 h x0), (e62 x0 h x2)⟩) (d2 (op (op x0 x0) (op x3 (op x2 x2))) x0) x3 (e62 x0 (op (op x0 x0) (op x3 (op x2 x2))) x2)
  have e70 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x0) (op x1 (op x2 x2))) x0) = x1 := fun x0 x1 x2 => ((e69 x0 x2 x1) : (d2 (op (op x0 x0) (op x1 (op x2 x2))) x0) = x1)
  have e71 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e17 (d2 x1 x0)).symm) : (op (op x0 x0) (d1 (d2 x1 x0))) = (op (op x0 x0) (op (d2 x1 x0) (op (d2 x1 x0) (d2 x1 x0))))).trans ((e62 x0 x1 (d2 x1 x0)) : (op (op x0 x0) (op (d2 x1 x0) (op (d2 x1 x0) (d2 x1 x0)))) = x1))
  have e95 : ∀ (x0 : M), (d2 (d1 (op x0 x0)) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e17 (op x0 x0)).symm) : (d2 (d1 (op x0 x0)) x0) = (d2 (op (op x0 x0) (op (op x0 x0) (op x0 x0))) x0)).trans ((e70 x0 (op x0 x0) x0) : (d2 (op (op x0 x0) (op (op x0 x0) (op x0 x0))) x0) = (op x0 x0)))
  have e96 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (d1 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op (op x0 x0) h) x0)) (e17 x1).symm) : (d2 (op (op x0 x0) (d1 x1)) x0) = (d2 (op (op x0 x0) (op x1 (op x1 x1))) x0)).trans ((e70 x0 x1 x1) : (d2 (op (op x0 x0) (op x1 (op x1 x1))) x0) = x1))
  have e116 : ∀ (x0 x1 : M), (d1 (d2 x0 x1)) = (d3 x0 x1) := fun x0 x1 => (((e67 x1 (d1 (d2 x0 x1))).symm : (d1 (d2 x0 x1)) = (d3 (op (op x1 x1) (d1 (d2 x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e71 x1 x0)) : (d3 (op (op x1 x1) (d1 (d2 x0 x1))) x1) = (d3 x0 x1)))
  have e119 : ∀ (x0 x1 : M), (i2 (d3 x0 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h)) (e116 x0 x1).symm) : (i2 (d3 x0 x1)) = (i2 (d1 (d2 x0 x1)))).trans ((e18 (d2 x0 x1)) : (i2 (d1 (d2 x0 x1))) = (d2 x0 x1)))
  have e126 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x0) := fun x0 x1 => ((((e67 x0 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d3 (op (op x0 x0) (op x0 (op x1 x1))) x0)).trans ((e116 (op (op x0 x0) (op x0 (op x1 x1))) x0).symm : (d3 (op (op x0 x0) (op x0 (op x1 x1))) x0) = (d1 (d2 (op (op x0 x0) (op x0 (op x1 x1))) x0)))).trans ((congrArg (fun (h : M) => (d1 h)) (e70 x0 x0 x1)) : (d1 (d2 (op (op x0 x0) (op x0 (op x1 x1))) x0)) = (d1 x0)))
  have e140 : ∀ (x0 x1 : M), (op x0 (d1 (op x1 x1))) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e126 (op x1 x1) x1).symm) : (op x0 (d1 (op x1 x1))) = (op x0 (op (op x1 x1) (op x1 x1)))).trans ((e126 x0 (op x1 x1)) : (op x0 (op (op x1 x1) (op x1 x1))) = (d1 x0)))
  have e167 : ∀ (x0 : M), (i1 (op x0 x0) x0) = (d1 (op x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e95 x0).symm) : (i1 (op x0 x0) x0) = (i1 (d2 (d1 (op x0 x0)) x0) x0)).trans ((e29 (d1 (op x0 x0)) x0) : (i1 (d2 (d1 (op x0 x0)) x0) x0) = (d1 (op x0 x0))))
  have e171 : ∀ (x0 x2 : M), (op (op x0 x0) (d1 (d2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d1 h)), (e96 x0 h)⟩) (op (op x0 x0) (d1 (d2 x2 x0))) x2 (e96 x0 (d2 x2 x0))
  obtain ⟨d4, e172⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 x1) (d1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (d1 x0)), fun x0 x1 => rfl⟩
  have e173 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1)) = (d4 x1 x0) := fun x0 x1 => ((e172 x1 x0).symm : (op (op x0 x0) (d1 x1)) = (d4 x1 x0))
  have e174 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e172 x0 x1)) : (d2 (d4 x0 x1) x1) = (d2 (op (op x1 x1) (d1 x0)) x1)).trans ((e96 x1 x0) : (d2 (op (op x1 x1) (d1 x0)) x1) = x0))
  have e175 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e172 (d2 x0 x1) x1) : (d4 (d2 x0 x1) x1) = (op (op x1 x1) (d1 (d2 x0 x1)))).trans ((e171 x1 x0) : (op (op x1 x1) (d1 (d2 x0 x1))) = x0))
  have e177 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e95 x0).symm : (op x0 x0) = (d2 (d1 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e140 (op x0 x0) x1).symm) : (d2 (d1 (op x0 x0)) x0) = (d2 (op (op x0 x0) (d1 (op x1 x1))) x0))).trans ((e96 x0 (op x1 x1)) : (d2 (op (op x0 x0) (d1 (op x1 x1))) x0) = (op x1 x1)))
  have e180 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e174 x0 x1).symm) : (i1 x0 x1) = (i1 (d2 (d4 x0 x1) x1) x1)).trans ((e29 (d4 x0 x1) x1) : (i1 (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e191 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d3 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d3 x1 x2))) (e177 x2 x0).symm) : (op (op x0 x0) (d3 x1 x2)) = (op (op x2 x2) (d3 x1 x2))).trans ((e66 x2 x1) : (op (op x2 x2) (d3 x1 x2)) = x1))
  have e193 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x0) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op h x1) x2)) (e177 x2 x0).symm) : (d3 (op (op x0 x0) x1) x2) = (d3 (op (op x2 x2) x1) x2)).trans ((e67 x2 x1) : (d3 (op (op x2 x2) x1) x2) = x1))
  have e194 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (op x1 x1)) := fun x0 x1 => (((e177 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e126 (op x1 x1) x1) : (op (op x1 x1) (op x1 x1)) = (d1 (op x1 x1))))
  have e197 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = (d4 x0 x2) := fun x0 x1 x2 => ((((e173 x1 x0).symm : (d4 x0 x1) = (op (op x1 x1) (d1 x0))).trans ((congrArg (fun (h : M) => (op h (d1 x0))) (e177 x2 x1).symm) : (op (op x1 x1) (d1 x0)) = (op (op x2 x2) (d1 x0)))).trans ((e173 x2 x0) : (op (op x2 x2) (d1 x0)) = (d4 x0 x2)))
  have e198 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e197 x0 x2 x1).symm) : (d2 (d4 x0 x1) x2) = (d2 (d4 x0 x2) x2)).trans ((e174 x0 x2) : (d2 (d4 x0 x2) x2) = x0))
  have e202 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 x1) x2) = (d1 x0) := fun x0 x1 x2 => (((e116 (d4 x0 x1) x2).symm : (d3 (d4 x0 x1) x2) = (d1 (d2 (d4 x0 x1) x2))).trans ((congrArg (fun (h : M) => (d1 h)) (e198 x0 x1 x2)) : (d1 (d2 (d4 x0 x1) x2)) = (d1 x0)))
  have e203 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e175 x0 x2).symm) : (d2 x0 x1) = (d2 (d4 (d2 x0 x2) x2) x1)).trans ((e198 (d2 x0 x2) x2 x1) : (d2 (d4 (d2 x0 x2) x2) x1) = (d2 x0 x2)))
  have e207 : ∀ (x0 x1 : M), (op x0 (i2 x0)) = (d2 (i2 x0) x1) := fun x0 x1 => (((e42 x0).symm : (op x0 (i2 x0)) = (d2 (i2 x0) (i2 x0))).trans ((e203 (i2 x0) (i2 x0) x1) : (d2 (i2 x0) (i2 x0)) = (d2 (i2 x0) x1)))
  have e210 : ∀ (x0 x1 : M), (d2 (d1 (op x0 x0)) x1) = (op x0 x0) := fun x0 x1 => (((e203 (d1 (op x0 x0)) x0 x1).symm : (d2 (d1 (op x0 x0)) x1) = (d2 (d1 (op x0 x0)) x0)).trans ((e95 x0) : (d2 (d1 (op x0 x0)) x0) = (op x0 x0)))
  have e211 : ∀ (x0 x1 : M), (op x0 x0) = (i2 (op x1 x1)) := fun x0 x1 => (((e18 (op x0 x0)).symm : (op x0 x0) = (i2 (d1 (op x0 x0)))).trans ((congrArg (fun (h : M) => (i2 h)) (e194 x1 x0).symm) : (i2 (d1 (op x0 x0))) = (i2 (op x1 x1))))
  have e230 : ∀ (x0 x1 : M), (op x0 (i2 (op x1 x1))) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e211 x0 x1).symm) : (op x0 (i2 (op x1 x1))) = (op x0 (op x0 x0))).trans ((e126 x0 x0) : (op x0 (op x0 x0)) = (d1 x0)))
  have e256 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (d3 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d3 h x2)) (fun (h : M) => ⟨(op (op x0 x0) h), (e193 x0 h x2)⟩) (op (op x0 x0) (d3 x3 x2)) x3 (e193 x0 (d3 x3 x2) x2)
  obtain ⟨d5, e257⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e258 : ∀ (x0 : M), (op (op x0 x0) x0) = (d5 x0) := fun x0 => ((e257 x0).symm : (op (op x0 x0) x0) = (d5 x0))
  have e259 : ∀ (x0 x1 : M), (d3 (d5 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e257 x0)) : (d3 (d5 x0) x1) = (d3 (op (op x0 x0) x0) x1)).trans ((e193 x0 x0 x1) : (d3 (op (op x0 x0) x0) x1) = x0))
  have e260 : ∀ (x0 x1 : M), (d5 (d3 x0 x1)) = x0 := fun x0 x1 => (((e257 (d3 x0 x1)) : (d5 (d3 x0 x1)) = (op (op (d3 x0 x1) (d3 x0 x1)) (d3 x0 x1))).trans ((e256 (d3 x0 x1) x1 x0) : (op (op (d3 x0 x1) (d3 x0 x1)) (d3 x0 x1)) = x0))
  have e269 : ∀ (x0 x1 : M), (d2 (d5 x0) x1) = (i2 x0) := fun x0 x1 => (((e119 (d5 x0) x1).symm : (d2 (d5 x0) x1) = (i2 (d3 (d5 x0) x1))).trans ((congrArg (fun (h : M) => (i2 h)) (e259 x0 x1)) : (i2 (d3 (d5 x0) x1)) = (i2 x0)))
  have e270 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d5 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e259 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d3 (d5 x1) x0))).trans ((e191 x0 (d5 x1) x0) : (op (op x0 x0) (d3 (d5 x1) x0)) = (d5 x1)))
  have e272 : ∀ (x0 x1 : M), (d4 x0 x1) = (d5 (d1 x0)) := fun x0 x1 => (((e260 (d4 x0 x1) x0).symm : (d4 x0 x1) = (d5 (d3 (d4 x0 x1) x0))).trans ((congrArg (fun (h : M) => (d5 h)) (e202 x0 x1 x0)) : (d5 (d3 (d4 x0 x1) x0)) = (d5 (d1 x0))))
  have e280 : ∀ (x0 x1 : M), (op (d1 (op x0 x0)) x1) = (d5 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e194 x1 x0).symm) : (op (d1 (op x0 x0)) x1) = (op (op x1 x1) x1)).trans ((e258 x1) : (op (op x1 x1) x1) = (d5 x1)))
  have e281 : ∀ (x0 x1 : M), (op (i2 (op x0 x0)) x1) = (d5 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e211 x1 x0).symm) : (op (i2 (op x0 x0)) x1) = (op (op x1 x1) x1)).trans ((e258 x1) : (op (op x1 x1) x1) = (d5 x1)))
  have e287 : ∀ (x0 x1 : M), (op x0 (d5 (op x1 x1))) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e270 x1 (op x1 x1)).symm) : (op x0 (d5 (op x1 x1))) = (op x0 (op (op x1 x1) (op x1 x1)))).trans ((e126 x0 (op x1 x1)) : (op x0 (op (op x1 x1) (op x1 x1))) = (d1 x0)))
  have e321 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => (((((e36 x0).symm : (d2 x0 x0) = (op (d1 x0) x0)).trans ((congrArg (fun (h : M) => (op (d1 x0) h)) (e18 x0).symm) : (op (d1 x0) x0) = (op (d1 x0) (i2 (d1 x0))))).trans ((e207 (d1 x0) x1) : (op (d1 x0) (i2 (d1 x0))) = (d2 (i2 (d1 x0)) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e18 x0)) : (d2 (i2 (d1 x0)) x1) = (d2 x0 x1)))
  have e489 : ∀ (x0 x1 : M), (i2 (op x0 x0)) = (d1 (op x1 (d1 x1))) := fun x0 x1 => (((((e269 (op x0 x0) x1).symm : (i2 (op x0 x0)) = (d2 (d5 (op x0 x0)) x1)).trans ((e28 x1 (d5 (op x0 x0))).symm : (d2 (d5 (op x0 x0)) x1) = (op (op x1 (op x1 (d5 (op x0 x0)))) (d5 (op x0 x0))))).trans ((e287 (op x1 (op x1 (d5 (op x0 x0)))) x0) : (op (op x1 (op x1 (d5 (op x0 x0)))) (d5 (op x0 x0))) = (d1 (op x1 (op x1 (d5 (op x0 x0))))))).trans ((congrArg (fun (h : M) => (d1 (op x1 h))) (e287 x1 x0)) : (d1 (op x1 (op x1 (d5 (op x0 x0))))) = (d1 (op x1 (d1 x1)))))
  have e758 : ∀ (x0 : M), (d5 (d1 (op x0 x0))) = (d1 (op x0 x0)) := fun x0 => ((((e272 (op x0 x0) x0).symm : (d5 (d1 (op x0 x0))) = (d4 (op x0 x0) x0)).trans ((e180 (op x0 x0) x0).symm : (d4 (op x0 x0) x0) = (i1 (op x0 x0) x0))).trans ((e167 x0) : (i1 (op x0 x0) x0) = (d1 (op x0 x0))))
  have e837 : ∀ (x0 : M), (d5 (i2 (op x0 x0))) = (op x0 x0) := fun x0 => ((((((e281 x0 (i2 (op x0 x0))).symm : (d5 (i2 (op x0 x0))) = (op (i2 (op x0 x0)) (i2 (op x0 x0)))).trans ((e210 (i2 (op x0 x0)) x0).symm : (op (i2 (op x0 x0)) (i2 (op x0 x0))) = (d2 (d1 (op (i2 (op x0 x0)) (i2 (op x0 x0)))) x0))).trans ((congrArg (fun (h : M) => (d2 (d1 h) x0)) (e230 (i2 (op x0 x0)) x0)) : (d2 (d1 (op (i2 (op x0 x0)) (i2 (op x0 x0)))) x0) = (d2 (d1 (d1 (i2 (op x0 x0)))) x0))).trans ((congrArg (fun (h : M) => (d2 (d1 h) x0)) (e19 (op x0 x0))) : (d2 (d1 (d1 (i2 (op x0 x0)))) x0) = (d2 (d1 (op x0 x0)) x0))).trans ((e210 x0 x0) : (d2 (d1 (op x0 x0)) x0) = (op x0 x0)))
  have e853 : ∀ (x0 : M), (d1 (op x0 x0)) = (d5 (op x0 x0)) := fun x0 => (((((((e758 x0).symm : (d1 (op x0 x0)) = (d5 (d1 (op x0 x0)))).trans ((e280 x0 (d1 (op x0 x0))).symm : (d5 (d1 (op x0 x0))) = (op (d1 (op x0 x0)) (d1 (op x0 x0))))).trans ((e837 (d1 (op x0 x0))).symm : (op (d1 (op x0 x0)) (d1 (op x0 x0))) = (d5 (i2 (op (d1 (op x0 x0)) (d1 (op x0 x0))))))).trans ((congrArg (fun (h : M) => (d5 (i2 h))) (e280 x0 (d1 (op x0 x0)))) : (d5 (i2 (op (d1 (op x0 x0)) (d1 (op x0 x0))))) = (d5 (i2 (d5 (d1 (op x0 x0))))))).trans ((congrArg (fun (h : M) => (d5 (i2 h))) (e758 x0)) : (d5 (i2 (d5 (d1 (op x0 x0))))) = (d5 (i2 (d1 (op x0 x0)))))).trans ((congrArg (fun (h : M) => (d5 h)) (e18 (op x0 x0))) : (d5 (i2 (d1 (op x0 x0)))) = (d5 (op x0 x0))))
  have e866 : ∀ (x0 : M), (i2 (op x0 x0)) = (op x0 x0) := fun x0 => ((((e269 (op x0 x0) x0).symm : (i2 (op x0 x0)) = (d2 (d5 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e853 x0).symm) : (d2 (d5 (op x0 x0)) x0) = (d2 (d1 (op x0 x0)) x0))).trans ((e95 x0) : (d2 (d1 (op x0 x0)) x0) = (op x0 x0)))
  have e882 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (op x1 (d1 x1))) := fun x0 x1 => (((e866 x0).symm : (op x0 x0) = (i2 (op x0 x0))).trans ((e489 x0 x1) : (i2 (op x0 x0)) = (d1 (op x1 (d1 x1)))))
  have e883 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 (d1 x1)) := fun x0 x1 => ((((e866 x0).symm : (op x0 x0) = (i2 (op x0 x0))).trans ((congrArg (fun (h : M) => (i2 h)) (e882 x0 x1)) : (i2 (op x0 x0)) = (i2 (d1 (op x1 (d1 x1)))))).trans ((e18 (op x1 (d1 x1))) : (i2 (d1 (op x1 (d1 x1)))) = (op x1 (d1 x1))))
  have e896 : ∀ (x0 x1 : M), (op x0 x0) = (op (i2 x1) x1) := fun x0 x1 => (((e883 x0 (i2 x1)) : (op x0 x0) = (op (i2 x1) (d1 (i2 x1)))).trans ((congrArg (fun (h : M) => (op (i2 x1) h)) (e19 x1)) : (op (i2 x1) (d1 (i2 x1))) = (op (i2 x1) x1)))
  have e909 : ∀ (x0 : M), (op x0 x0) = (d2 x0 x0) := fun x0 => ((((((congrArg (fun (h : M) => (op h x0)) (e19 x0).symm) : (op x0 x0) = (op (d1 (i2 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e126 (i2 x0) x0).symm) : (op (d1 (i2 x0)) x0) = (op (op (i2 x0) (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op (i2 x0) h) x0)) (e896 x0 x0)) : (op (op (i2 x0) (op x0 x0)) x0) = (op (op (i2 x0) (op (i2 x0) x0)) x0))).trans ((e28 (i2 x0) x0) : (op (op (i2 x0) (op (i2 x0) x0)) x0) = (d2 x0 (i2 x0)))).trans ((e321 x0 (i2 x0)).symm : (d2 x0 (i2 x0)) = (d2 x0 x0)))
  have e919 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x1 x1) := fun x0 x1 => ((((e909 x0).symm : (d2 x0 x0) = (op x0 x0)).trans ((e177 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e909 x1) : (op x1 x1) = (d2 x1 x1)))
  have e924 : ∀ (x0 x1 : M), (i2 x0) = (d2 x1 x1) := fun x0 x1 => (((e269 x0 (d5 x0)).symm : (i2 x0) = (d2 (d5 x0) (d5 x0))).trans ((e919 (d5 x0) x1) : (d2 (d5 x0) (d5 x0)) = (d2 x1 x1)))
  have e926 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => (((e924 (d1 x1) x0).symm : (d2 x0 x0) = (i2 (d1 x1))).trans ((e18 x1) : (i2 (d1 x1)) = x1))
  intro ua ub
  exact (e926 ua ua).symm.trans (e926 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x1 (op x1 x0)) x0) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

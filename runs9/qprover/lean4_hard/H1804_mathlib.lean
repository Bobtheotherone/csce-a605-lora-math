import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 (op x1 x1)) x0)) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 (op x1 x1)) x0)) (op x2 x2))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op c910 (op c910 c910)) c900)) = (op c901 (op (op c910 (op c910 c910)) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 (op x0 x0)) x1)) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 (op x0 x0)) x1)) (op x2 x2))) = x1)
    have s2_4 : (op c900 (op (op c910 (op c910 c910)) c900)) = (op c901 (op (op c910 (op c910 c910)) c901)) := (hyp : (op c900 (op (op c910 (op c910 c910)) c900)) = (op c901 (op (op c910 (op c910 c910)) c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op (op c910 (op c910 c910)) c900)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 c900)))) s2_4) : (op c910 (op (op c900 (op (op c910 (op c910 c910)) c900)) (op c900 c900))) = (op c910 (op (op c901 (op (op c910 (op c910 c910)) c901)) (op c900 c900))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op (op c910 (op c910 c910)) c901)) (op c900 c900))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 (op x1 x1)) (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 (op x1 x1)) x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 (op x1 x1)) x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 (op x0 x0)) x1)) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 (op x0 x0)) x1)) (op x2 x2))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (op x1 (op x1 x1)) (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (op x1 (op x1 x1)) (i1 x0 x1))) = x0)
    have s4_8 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x2))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x2)))) (s4_6 x1 x0).symm) : (op x0 (op x1 (op x2 x2))) = (op x0 (op (op (i1 x1 x0) (op (op x0 (op x0 x0)) (i1 x1 x0))) (op x2 x2)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op (op x0 (op x0 x0)) (i1 x1 x0))) (op x2 x2))) = (i1 x1 x0)))
    have s4_12 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_10 x0 c900 c910).symm : (i1 c900 x0) = (op x0 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op x0 h)) s4_8) : (op x0 (op c900 (op c910 c910))) = (op x0 (op c901 (op c910 c910))))).trans ((s4_10 x0 c901 c910) : (op x0 (op c901 (op c910 c910))) = (i1 c901 x0)))
    have s4_21 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (i1 c900 c900) (op (op c900 (op c900 c900)) (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op h (op (op c900 (op c900 c900)) (i1 c900 c900)))) (s4_12 c900)) : (op (i1 c900 c900) (op (op c900 (op c900 c900)) (i1 c900 c900))) = (op (i1 c901 c900) (op (op c900 (op c900 c900)) (i1 c900 c900))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c900) (op (op c900 (op c900 c900)) h))) (s4_12 c900)) : (op (i1 c901 c900) (op (op c900 (op c900 c900)) (i1 c900 c900))) = (op (i1 c901 c900) (op (op c900 (op c900 c900)) (i1 c901 c900))))).trans ((s4_6 c901 c900) : (op (i1 c901 c900) (op (op c900 (op c900 c900)) (i1 c901 c900))) = c901))
    exact (s4_21 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x1)) x1) x0 (e4 x1 (op x0 (op x1 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 (op x0 x0)) x1)) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 (op x0 x0)) x1)) (op x2 x2))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x1)) x1) = x0)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 (op x1 x1)) x0)) := ⟨fun x0 x1 => (op x0 (op (op x1 (op x1 x1)) x0)), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op x0 (op (op x1 (op x1 x1)) x0)) = (d1 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op x0 (op (op x1 (op x1 x1)) x0)) = (d1 x0 x1))
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x2)))) (e15 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op x2 x2))) = (op x0 (op (op x1 (op (op x0 (op x0 x0)) x1)) (op x2 x2)))).trans ((e6 x0 x1 x2) : (op x0 (op (op x1 (op (op x0 (op x0 x0)) x1)) (op x2 x2))) = x1))
  have e24 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op x2 x2)), (e23 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op x2 x2)) x3 (e23 x0 (op x0 x3) x2)
  obtain ⟨d2, e25⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x0 x0)) = (d2 x0 x1) := fun x0 x1 => ((e25 x0 x1).symm : (op (d1 x0 x1) (op x0 x0)) = (d2 x0 x1))
  have e27 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e25 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op x1 x1)))).trans ((e23 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op x1 x1))) = x1))
  have e28 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e25 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op x0 x1) (op x0 x1)))).trans ((e24 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op x0 x1) (op x0 x1))) = x1))
  have e29 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (op (d1 (op x0 x1) x0) (op x2 x2)) = x1)
  have e30 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op x2 x2))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x2 x2)))) (fun (h : M) => ⟨(d1 h x0), (e23 x0 h x2)⟩) (d1 (op x0 (op x3 (op x2 x2))) x0) x3 (e23 x0 (op x0 (op x3 (op x2 x2))) x2)
  have e31 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op x2 x2))) x0) = x1 := fun x0 x1 x2 => ((e30 x0 x2 x1) : (d1 (op x0 (op x1 (op x2 x2))) x0) = x1)
  have e37 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (i2 x1 x0)) := fun x0 x1 => (((e28 (i2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (d2 (op (i2 x1 x0) (op x0 x0)) (i2 x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i2 x1 x0))) (e9 x1 x0)) : (d2 (op (i2 x1 x0) (op x0 x0)) (i2 x1 x0)) = (d2 x1 (i2 x1 x0))))
  have e42 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1)) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1))) (e26 x0 x1).symm) : (d2 (d2 x0 x1) (d1 x0 x1)) = (d2 (op (d1 x0 x1) (op x0 x0)) (d1 x0 x1))).trans ((e28 (d1 x0 x1) (op x0 x0)) : (d2 (op (d1 x0 x1) (op x0 x0)) (d1 x0 x1)) = (op x0 x0)))
  have e45 : ∀ (x0 x1 x2 : M), (i2 x0 x1) = (d1 (op x2 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1)) (e29 x2 x0 x1).symm) : (i2 x0 x1) = (i2 (op (d1 (op x2 x0) x2) (op x1 x1)) x1)).trans ((e10 (d1 (op x2 x0) x2) x1) : (i2 (op (d1 (op x2 x0) x2) (op x1 x1)) x1) = (d1 (op x2 x0) x2)))
  have e68 : ∀ (x0 x1 : M), (d2 (d2 x0 (i2 x0 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e37 x1 x0).symm) : (d2 (d2 x0 (i2 x0 x1)) x1) = (d2 (op x1 x1) x1)).trans ((e28 x1 x1) : (d2 (op x1 x1) x1) = x1))
  have e82 : ∀ (x0 x1 x2 : M), (i2 (d2 x0 x1) x2) = (d1 x0 x1) := fun x0 x1 x2 => (((e45 (d2 x0 x1) x2 x1) : (i2 (d2 x0 x1) x2) = (d1 (op x1 (d2 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e27 x1 x0)) : (d1 (op x1 (d2 x0 x1)) x1) = (d1 x0 x1)))
  have e86 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1) (op x2 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x2))) (e45 x0 x1 x0)) : (op (i2 x0 x1) (op x2 x2)) = (op (d1 (op x0 x0) x0) (op x2 x2))).trans ((e29 x0 x0 x2) : (op (d1 (op x0 x0) x0) (op x2 x2)) = x0))
  have e87 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x1)) x2) = x0 := fun x0 x1 x2 => (((e45 (op x0 (op x1 x1)) x2 x0) : (i2 (op x0 (op x1 x1)) x2) = (d1 (op x0 (op x0 (op x1 x1))) x0)).trans ((e31 x0 x0 x1) : (d1 (op x0 (op x0 (op x1 x1))) x0) = x0))
  have e98 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = (d1 x0 (i2 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e86 x1 x2 (i2 x1 x2)).symm) : (op x0 (op x1 x0)) = (op x0 (op (op (i2 x1 x2) (op (i2 x1 x2) (i2 x1 x2))) x0))).trans ((e15 x0 (i2 x1 x2)) : (op x0 (op (op (i2 x1 x2) (op (i2 x1 x2) (i2 x1 x2))) x0)) = (d1 x0 (i2 x1 x2))))
  have e105 : ∀ (x1 x2 x3 : M), (op (i2 x3 x2) (op x1 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x2)) (fun (h : M) => ⟨(op h (op x1 x1)), (e87 h x1 x2)⟩) (op (i2 x3 x2) (op x1 x1)) x3 (e87 (i2 x3 x2) x1 x2)
  obtain ⟨d3, e106⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e107 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d3 x0) := fun x0 => ((e106 x0).symm : (op x0 (op x0 x0)) = (d3 x0))
  have e108 : ∀ (x0 x1 : M), (i2 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e106 x0)) : (i2 (d3 x0) x1) = (i2 (op x0 (op x0 x0)) x1)).trans ((e87 x0 x0 x1) : (i2 (op x0 (op x0 x0)) x1) = x0))
  have e109 : ∀ (x0 x1 : M), (d3 (i2 x0 x1)) = x0 := fun x0 x1 => (((e106 (i2 x0 x1)) : (d3 (i2 x0 x1)) = (op (i2 x0 x1) (op (i2 x0 x1) (i2 x0 x1)))).trans ((e105 (i2 x0 x1) x1 x0) : (op (i2 x0 x1) (op (i2 x0 x1) (i2 x0 x1))) = x0))
  have e112 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e28 x0 (op x0 x0)).symm : (op x0 x0) = (d2 (op x0 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 (op x0 (op x0 x0)) h)) (e87 x0 x0 x1).symm) : (d2 (op x0 (op x0 x0)) x0) = (d2 (op x0 (op x0 x0)) (i2 (op x0 (op x0 x0)) x1)))).trans ((e37 x1 (op x0 (op x0 x0))).symm : (d2 (op x0 (op x0 x0)) (i2 (op x0 (op x0 x0)) x1)) = (op x1 x1)))
  have e113 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e28 x0 (op x0 x0)).symm) : (d2 (op x0 x0) x1) = (d2 (d2 (op x0 (op x0 x0)) x0) x1)).trans ((congrArg (fun (h : M) => (d2 (d2 (op x0 (op x0 x0)) h) x1)) (e87 x0 x0 x1).symm) : (d2 (d2 (op x0 (op x0 x0)) x0) x1) = (d2 (d2 (op x0 (op x0 x0)) (i2 (op x0 (op x0 x0)) x1)) x1))).trans ((e68 (op x0 (op x0 x0)) x1) : (d2 (d2 (op x0 (op x0 x0)) (i2 (op x0 (op x0 x0)) x1)) x1) = x1))
  have e115 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (d3 x1) x1) := fun x0 x1 => (((e37 x0 (d3 x1)) : (op x0 x0) = (d2 (d3 x1) (i2 (d3 x1) x0))).trans ((congrArg (fun (h : M) => (d2 (d3 x1) h)) (e108 x1 x0)) : (d2 (d3 x1) (i2 (d3 x1) x0)) = (d2 (d3 x1) x1)))
  have e119 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e108 x0 x0).symm) : (op x0 (op x1 x1)) = (op (i2 (d3 x0) x0) (op x1 x1))).trans ((e86 (d3 x0) x0 x1) : (op (i2 (d3 x0) x0) (op x1 x1)) = (d3 x0)))
  have e121 : ∀ (x0 x1 : M), (d3 (d1 (op x0 x1) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h)) (e45 x1 x0 x0).symm) : (d3 (d1 (op x0 x1) x0)) = (d3 (i2 x1 x0))).trans ((e109 x1 x0) : (d3 (i2 x1 x0)) = x1))
  have e122 : ∀ (x0 x1 : M), (d3 (d1 x0 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h)) (e82 x0 x1 x0).symm) : (d3 (d1 x0 x1)) = (d3 (i2 (d2 x0 x1) x0))).trans ((e109 (d2 x0 x1) x0) : (d3 (i2 (d2 x0 x1) x0)) = (d2 x0 x1)))
  have e124 : ∀ (x0 : M), (d2 (d3 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e107 x0).symm) : (d2 (d3 x0) x0) = (d2 (op x0 (op x0 x0)) x0)).trans ((e28 x0 (op x0 x0)) : (d2 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e147 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (d3 x1) x1) := fun x0 x1 => ((((e87 (op x0 x0) x0 x0).symm : (op x0 x0) = (i2 (op (op x0 x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e115 (op x0 x0) x1)) : (i2 (op (op x0 x0) (op x0 x0)) x0) = (i2 (d2 (d3 x1) x1) x0))).trans ((e82 (d3 x1) x1 x0) : (i2 (d2 (d3 x1) x1) x0) = (d1 (d3 x1) x1)))
  have e172 : ∀ (x0 x1 : M), (op x0 x0) = (d3 (op x1 x1)) := fun x0 x1 => (((e112 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e119 (op x1 x1) x1) : (op (op x1 x1) (op x1 x1)) = (d3 (op x1 x1))))
  have e177 : ∀ (x0 x2 : M), (d1 (op x0 (d3 x2)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d1 (op x0 h) x0), (e121 x0 h)⟩) (d1 (op x0 (d3 x2)) x0) x2 (e121 x0 (d3 x2))
  obtain ⟨d4, e178⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d1 (op x0 x0) x0) := ⟨fun x0 => (d1 (op x0 x0) x0), fun x0 => rfl⟩
  have e180 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e178 x0)) : (d3 (d4 x0)) = (d3 (d1 (op x0 x0) x0))).trans ((e121 x0 x0) : (d3 (d1 (op x0 x0) x0)) = x0))
  have e181 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e178 (d3 x0)) : (d4 (d3 x0)) = (d1 (op (d3 x0) (d3 x0)) (d3 x0))).trans ((e177 (d3 x0) x0) : (d1 (op (d3 x0) (d3 x0)) (d3 x0)) = x0))
  have e187 : ∀ (x0 x1 : M), (i2 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e180 x0).symm) : (i2 x0 x1) = (i2 (d3 (d4 x0)) x1)).trans ((e108 (d4 x0) x1) : (i2 (d3 (d4 x0)) x1) = (d4 x0)))
  have e188 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (d4 x1)) := fun x0 x1 => (((e115 x0 (d4 x1)) : (op x0 x0) = (d2 (d3 (d4 x1)) (d4 x1))).trans ((congrArg (fun (h : M) => (d2 h (d4 x1))) (e180 x1)) : (d2 (d3 (d4 x1)) (d4 x1)) = (d2 x1 (d4 x1))))
  have e198 : ∀ (x0 x1 : M), (d4 (d2 x0 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h)) (e122 x0 x1).symm) : (d4 (d2 x0 x1)) = (d4 (d3 (d1 x0 x1)))).trans ((e181 (d1 x0 x1)) : (d4 (d3 (d1 x0 x1))) = (d1 x0 x1)))
  have e199 : ∀ (x0 : M), (op (d4 x0) (d4 x0)) = (d2 x0 (d4 x0)) := fun x0 => (((e124 (d4 x0)).symm : (op (d4 x0) (d4 x0)) = (d2 (d3 (d4 x0)) (d4 x0))).trans ((congrArg (fun (h : M) => (d2 h (d4 x0))) (e180 x0)) : (d2 (d3 (d4 x0)) (d4 x0)) = (d2 x0 (d4 x0))))
  have e204 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 (d4 x1)) := fun x0 x1 => (((e147 x0 (d4 x1)) : (op x0 x0) = (d1 (d3 (d4 x1)) (d4 x1))).trans ((congrArg (fun (h : M) => (d1 h (d4 x1))) (e180 x1)) : (d1 (d3 (d4 x1)) (d4 x1)) = (d1 x1 (d4 x1))))
  have e226 : ∀ (x0 : M), (d3 (op x0 x0)) = (op x0 x0) := fun x0 => (((((e119 (op x0 x0) x0).symm : (d3 (op x0 x0)) = (op (op x0 x0) (op x0 x0))).trans ((e124 (op x0 x0)).symm : (op (op x0 x0) (op x0 x0)) = (d2 (d3 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e172 x0 x0).symm) : (d2 (d3 (op x0 x0)) (op x0 x0)) = (d2 (op x0 x0) (op x0 x0)))).trans ((e113 x0 (op x0 x0)) : (d2 (op x0 x0) (op x0 x0)) = (op x0 x0)))
  have e257 : ∀ (x0 x1 : M), (op x0 (d1 x1 (d4 x1))) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e204 x0 x1).symm) : (op x0 (d1 x1 (d4 x1))) = (op x0 (op x0 x0))).trans ((e119 x0 x0) : (op x0 (op x0 x0)) = (d3 x0)))
  have e272 : ∀ (x0 : M), (d4 (op x0 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e226 x0).symm) : (d4 (op x0 x0)) = (d4 (d3 (op x0 x0)))).trans ((e181 (op x0 x0)) : (d4 (d3 (op x0 x0))) = (op x0 x0)))
  have e401 : ∀ (x0 : M), (d1 x0 (d4 x0)) = (d2 x0 (d4 x0)) := fun x0 => (((((((e198 x0 (d4 x0)).symm : (d1 x0 (d4 x0)) = (d4 (d2 x0 (d4 x0)))).trans ((congrArg (fun (h : M) => (d4 h)) (e122 x0 (d4 x0)).symm) : (d4 (d2 x0 (d4 x0))) = (d4 (d3 (d1 x0 (d4 x0)))))).trans ((congrArg (fun (h : M) => (d4 h)) (e257 (d1 x0 (d4 x0)) x0).symm) : (d4 (d3 (d1 x0 (d4 x0)))) = (d4 (op (d1 x0 (d4 x0)) (d1 x0 (d4 x0)))))).trans ((e272 (d1 x0 (d4 x0))) : (d4 (op (d1 x0 (d4 x0)) (d1 x0 (d4 x0)))) = (op (d1 x0 (d4 x0)) (d1 x0 (d4 x0))))).trans ((e257 (d1 x0 (d4 x0)) x0) : (op (d1 x0 (d4 x0)) (d1 x0 (d4 x0))) = (d3 (d1 x0 (d4 x0))))).trans ((e122 x0 (d4 x0)) : (d3 (d1 x0 (d4 x0))) = (d2 x0 (d4 x0))))
  have e448 : ∀ (x0 : M), (d2 x0 (d4 x0)) = (op x0 x0) := fun x0 => (((((e113 x0 (d2 x0 (d4 x0))).symm : (d2 x0 (d4 x0)) = (d2 (op x0 x0) (d2 x0 (d4 x0)))).trans ((congrArg (fun (h : M) => (d2 (op x0 x0) h)) (e401 x0).symm) : (d2 (op x0 x0) (d2 x0 (d4 x0))) = (d2 (op x0 x0) (d1 x0 (d4 x0))))).trans ((congrArg (fun (h : M) => (d2 h (d1 x0 (d4 x0)))) (e188 x0 x0)) : (d2 (op x0 x0) (d1 x0 (d4 x0))) = (d2 (d2 x0 (d4 x0)) (d1 x0 (d4 x0))))).trans ((e42 x0 (d4 x0)) : (d2 (d2 x0 (d4 x0)) (d1 x0 (d4 x0))) = (op x0 x0)))
  have e453 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 x0 (d4 x1)) := fun x0 x1 => (((e98 x0 x1 x0) : (op x0 (op x1 x0)) = (d1 x0 (i2 x1 x0))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e187 x1 x0)) : (d1 x0 (i2 x1 x0)) = (d1 x0 (d4 x1))))
  have e459 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((((((((e448 x0).symm : (op x0 x0) = (d2 x0 (d4 x0))).trans ((e199 x0).symm : (d2 x0 (d4 x0)) = (op (d4 x0) (d4 x0)))).trans ((e448 (d4 x0)).symm : (op (d4 x0) (d4 x0)) = (d2 (d4 x0) (d4 (d4 x0))))).trans ((e401 (d4 x0)).symm : (d2 (d4 x0) (d4 (d4 x0))) = (d1 (d4 x0) (d4 (d4 x0))))).trans ((e453 (d4 x0) (d4 x0)).symm : (d1 (d4 x0) (d4 (d4 x0))) = (op (d4 x0) (op (d4 x0) (d4 x0))))).trans ((congrArg (fun (h : M) => (op (d4 x0) h)) (e199 x0)) : (op (d4 x0) (op (d4 x0) (d4 x0))) = (op (d4 x0) (d2 x0 (d4 x0))))).trans ((congrArg (fun (h : M) => (op (d4 x0) h)) (e448 x0)) : (op (d4 x0) (d2 x0 (d4 x0))) = (op (d4 x0) (op x0 x0)))).trans ((e119 (d4 x0) x0) : (op (d4 x0) (op x0 x0)) = (d3 (d4 x0)))).trans ((e180 x0) : (d3 (d4 x0)) = x0))
  have e471 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e459 x0).symm : x0 = (op x0 x0)).trans ((e112 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e459 x1) : (op x1 x1) = x1))
  intro ua ub
  exact (e471 ua ua).symm.trans (e471 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 (op x1 x1)) x0)) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

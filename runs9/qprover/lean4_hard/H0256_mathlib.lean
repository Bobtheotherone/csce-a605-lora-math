import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x1 (op x1 x0))) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x1 (op x1 x0))) (op x2 x2))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 (op c910 c900))) = (op c901 (op c910 (op c910 c901))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x0 (op x0 x1))) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x0 (op x0 x1))) (op x2 x2))) = x1)
    have s2_4 : (op c900 (op c910 (op c910 c900))) = (op c901 (op c910 (op c910 c901))) := (hyp : (op c900 (op c910 (op c910 c900))) = (op c901 (op c910 (op c910 c901))))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op (op c900 (op c910 (op c910 c900))) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h (op c900 c900)))) s2_4) : (op (op c910 c910) (op (op c900 (op c910 (op c910 c900))) (op c900 c900))) = (op (op c910 c910) (op (op c901 (op c910 (op c910 c901))) (op c900 c900))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op (op c901 (op c910 (op c910 c901))) (op c900 c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (op x1 (i1 x2 x1)))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 (op x1 x0)))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 (op x1 x0)))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x0 (op x0 x1))) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x0 (op x0 x1))) (op x2 x2))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (op x1 (i1 x0 x1)))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (op x1 (i1 x0 x1)))) = x0)
    have s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x2 x2))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x2 x2)))) (s4_6 x1 x0).symm) : (op (op x0 x0) (op x1 (op x2 x2))) = (op (op x0 x0) (op (op (i1 x1 x0) (op x0 (op x0 (i1 x1 x0)))) (op x2 x2)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op (op (i1 x1 x0) (op x0 (op x0 (i1 x1 x0)))) (op x2 x2))) = (i1 x1 x0)))
    have s4_21 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_15 x0 c900 c900).symm : (i1 c900 x0) = (op (op x0 x0) (op c900 (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) s4_8) : (op (op x0 x0) (op c900 (op c900 c900))) = (op (op x0 x0) (op c901 (op c901 c901))))).trans ((s4_15 x0 c901 c901) : (op (op x0 x0) (op c901 (op c901 c901))) = (i1 c901 x0)))
    have s4_25 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (i1 c900 c900) (op c900 (op c900 (i1 c900 c900))))).trans ((congrArg (fun (h : M) => (op h (op c900 (op c900 (i1 c900 c900))))) (s4_21 c900)) : (op (i1 c900 c900) (op c900 (op c900 (i1 c900 c900)))) = (op (i1 c901 c900) (op c900 (op c900 (i1 c900 c900)))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c900) (op c900 (op c900 h)))) (s4_21 c900)) : (op (i1 c901 c900) (op c900 (op c900 (i1 c900 c900)))) = (op (i1 c901 c900) (op c900 (op c900 (i1 c901 c900)))))).trans ((s4_6 c901 c900) : (op (i1 c901 c900) (op c900 (op c900 (i1 c901 c900)))) = c901))
    exact (s4_25 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => j4 (i2 (op x0 (op x0 x0))) x0 (e4 (op x0 (op x0 x0)))
  have e8 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x0 (op x0 x1))) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x0 (op x0 x1))) (op x2 x2))) = x1)
  have e12 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => ((e5 x0) : (i2 (op x0 (op x0 x0))) = x0)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e18 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e16 x0)) : (i2 (d1 x0)) = (i2 (op x0 (op x0 x0)))).trans ((e12 x0) : (i2 (op x0 (op x0 x0))) = x0))
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d2 x0 x1) := fun x0 x1 => ((e27 x0 x1).symm : (op x0 (op x1 (op x1 x0))) = (d2 x0 x1))
  have e36 : ∀ (x0 : M), (op x0 (d1 x0)) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x0).symm) : (op x0 (d1 x0)) = (op x0 (op x0 (op x0 x0)))).trans ((e28 x0 x0) : (op x0 (op x0 (op x0 x0))) = (d2 x0 x0)))
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d2 x1 x0) (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x2 x2)))) (e28 x1 x0).symm) : (op (op x0 x0) (op (d2 x1 x0) (op x2 x2))) = (op (op x0 x0) (op (op x1 (op x0 (op x0 x1))) (op x2 x2)))).trans ((e8 x0 x1 x2) : (op (op x0 x0) (op (op x1 (op x0 (op x0 x1))) (op x2 x2))) = x1))
  have e48 : ∀ (x0 x2 x3 : M), (op (d2 (op (op x0 x0) x3) x0) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d2 h x0) (op x2 x2)), (e47 x0 h x2)⟩) (op (d2 (op (op x0 x0) x3) x0) (op x2 x2)) x3 (e47 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d3, e49⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (d2 x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e51 : ∀ (x0 x1 : M), (op (op x0 x0) (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e49 x1 x0)) : (op (op x0 x0) (d3 x1 x0)) = (op (op x0 x0) (op (d2 x1 x0) (op x1 x1)))).trans ((e47 x0 x1 x1) : (op (op x0 x0) (op (d2 x1 x0) (op x1 x1))) = x1))
  have e52 : ∀ (x0 x1 : M), (d3 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e49 (op (op x0 x0) x1) x0) : (d3 (op (op x0 x0) x1) x0) = (op (d2 (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) (op (op x0 x0) x1)))).trans ((e48 x0 (op (op x0 x0) x1) x1) : (op (d2 (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) = x1))
  have e54 : ∀ (x0 x2 x3 : M), (d2 (op (op x0 x0) (op x3 (op x2 x2))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op h (op x2 x2)))) (fun (h : M) => ⟨(d2 h x0), (e47 x0 h x2)⟩) (d2 (op (op x0 x0) (op x3 (op x2 x2))) x0) x3 (e47 x0 (op (op x0 x0) (op x3 (op x2 x2))) x2)
  have e55 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x0) (op x1 (op x2 x2))) x0) = x1 := fun x0 x1 x2 => ((e54 x0 x2 x1) : (d2 (op (op x0 x0) (op x1 (op x2 x2))) x0) = x1)
  have e56 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e17 (d2 x1 x0)).symm) : (op (op x0 x0) (d1 (d2 x1 x0))) = (op (op x0 x0) (op (d2 x1 x0) (op (d2 x1 x0) (d2 x1 x0))))).trans ((e47 x0 x1 (d2 x1 x0)) : (op (op x0 x0) (op (d2 x1 x0) (op (d2 x1 x0) (d2 x1 x0)))) = x1))
  have e82 : ∀ (x0 : M), (d2 (d1 (op x0 x0)) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e17 (op x0 x0)).symm) : (d2 (d1 (op x0 x0)) x0) = (d2 (op (op x0 x0) (op (op x0 x0) (op x0 x0))) x0)).trans ((e55 x0 (op x0 x0) x0) : (d2 (op (op x0 x0) (op (op x0 x0) (op x0 x0))) x0) = (op x0 x0)))
  have e83 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (d1 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op (op x0 x0) h) x0)) (e17 x1).symm) : (d2 (op (op x0 x0) (d1 x1)) x0) = (d2 (op (op x0 x0) (op x1 (op x1 x1))) x0)).trans ((e55 x0 x1 x1) : (d2 (op (op x0 x0) (op x1 (op x1 x1))) x0) = x1))
  have e96 : ∀ (x0 x1 : M), (d1 (d2 x0 x1)) = (d3 x0 x1) := fun x0 x1 => (((e52 x1 (d1 (d2 x0 x1))).symm : (d1 (d2 x0 x1)) = (d3 (op (op x1 x1) (d1 (d2 x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e56 x1 x0)) : (d3 (op (op x1 x1) (d1 (d2 x0 x1))) x1) = (d3 x0 x1)))
  have e99 : ∀ (x0 x1 : M), (i2 (d3 x0 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h)) (e96 x0 x1).symm) : (i2 (d3 x0 x1)) = (i2 (d1 (d2 x0 x1)))).trans ((e18 (d2 x0 x1)) : (i2 (d1 (d2 x0 x1))) = (d2 x0 x1)))
  have e105 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x0) := fun x0 x1 => ((((e52 x0 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d3 (op (op x0 x0) (op x0 (op x1 x1))) x0)).trans ((e96 (op (op x0 x0) (op x0 (op x1 x1))) x0).symm : (d3 (op (op x0 x0) (op x0 (op x1 x1))) x0) = (d1 (d2 (op (op x0 x0) (op x0 (op x1 x1))) x0)))).trans ((congrArg (fun (h : M) => (d1 h)) (e55 x0 x0 x1)) : (d1 (d2 (op (op x0 x0) (op x0 (op x1 x1))) x0)) = (d1 x0)))
  have e115 : ∀ (x0 x1 : M), (op x0 (d1 (op x1 x1))) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e105 (op x1 x1) x1).symm) : (op x0 (d1 (op x1 x1))) = (op x0 (op (op x1 x1) (op x1 x1)))).trans ((e105 x0 (op x1 x1)) : (op x0 (op (op x1 x1) (op x1 x1))) = (d1 x0)))
  have e149 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e82 x0).symm : (op x0 x0) = (d2 (d1 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e115 (op x0 x0) x1).symm) : (d2 (d1 (op x0 x0)) x0) = (d2 (op (op x0 x0) (d1 (op x1 x1))) x0))).trans ((e83 x0 (op x1 x1)) : (d2 (op (op x0 x0) (d1 (op x1 x1))) x0) = (op x1 x1)))
  have e165 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d3 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d3 x1 x2))) (e149 x2 x0).symm) : (op (op x0 x0) (d3 x1 x2)) = (op (op x2 x2) (d3 x1 x2))).trans ((e51 x2 x1) : (op (op x2 x2) (d3 x1 x2)) = x1))
  have e166 : ∀ (x0 x1 : M), (op x0 x0) = (d3 (op x1 x1) x0) := fun x0 x1 => (((e52 x0 (op x0 x0)).symm : (op x0 x0) = (d3 (op (op x0 x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e149 (op x0 x0) x1)) : (d3 (op (op x0 x0) (op x0 x0)) x0) = (d3 (op x1 x1) x0)))
  have e167 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x0) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op h x1) x2)) (e149 x2 x0).symm) : (d3 (op (op x0 x0) x1) x2) = (d3 (op (op x2 x2) x1) x2)).trans ((e52 x2 x1) : (d3 (op (op x2 x2) x1) x2) = x1))
  have e234 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (d3 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d3 h x2)) (fun (h : M) => ⟨(op (op x0 x0) h), (e167 x0 h x2)⟩) (op (op x0 x0) (d3 x3 x2)) x3 (e167 x0 (d3 x3 x2) x2)
  obtain ⟨d5, e235⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e237 : ∀ (x0 x1 : M), (d3 (d5 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e235 x0)) : (d3 (d5 x0) x1) = (d3 (op (op x0 x0) x0) x1)).trans ((e167 x0 x0 x1) : (d3 (op (op x0 x0) x0) x1) = x0))
  have e238 : ∀ (x0 x1 : M), (d5 (d3 x0 x1)) = x0 := fun x0 x1 => (((e235 (d3 x0 x1)) : (d5 (d3 x0 x1)) = (op (op (d3 x0 x1) (d3 x0 x1)) (d3 x0 x1))).trans ((e234 (d3 x0 x1) x1 x0) : (op (op (d3 x0 x1) (d3 x0 x1)) (d3 x0 x1)) = x0))
  have e250 : ∀ (x0 x1 : M), (d2 (d5 x0) x1) = (i2 x0) := fun x0 x1 => (((e99 (d5 x0) x1).symm : (d2 (d5 x0) x1) = (i2 (d3 (d5 x0) x1))).trans ((congrArg (fun (h : M) => (i2 h)) (e237 x0 x1)) : (i2 (d3 (d5 x0) x1)) = (i2 x0)))
  have e251 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d5 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e237 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d3 (d5 x1) x0))).trans ((e165 x0 (d5 x1) x0) : (op (op x0 x0) (d3 (d5 x1) x0)) = (d5 x1)))
  have e254 : ∀ (x0 x1 : M), (op x0 x0) = (d5 (op x1 x1)) := fun x0 x1 => (((e238 (op x0 x0) x1).symm : (op x0 x0) = (d5 (d3 (op x0 x0) x1))).trans ((congrArg (fun (h : M) => (d5 h)) (e166 x1 x0).symm) : (d5 (d3 (op x0 x0) x1)) = (d5 (op x1 x1))))
  have e270 : ∀ (x0 x1 : M), (op x0 (d5 (op x1 x1))) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e251 x1 (op x1 x1)).symm) : (op x0 (d5 (op x1 x1))) = (op x0 (op (op x1 x1) (op x1 x1)))).trans ((e105 x0 (op x1 x1)) : (op x0 (op (op x1 x1) (op x1 x1))) = (d1 x0)))
  have e280 : ∀ (x0 x1 : M), (op (d5 (op x0 x0)) x1) = (d5 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e251 x0 (op x0 x0)).symm) : (op (d5 (op x0 x0)) x1) = (op (op (op x0 x0) (op x0 x0)) x1)).trans ((e251 (op x0 x0) x1) : (op (op (op x0 x0) (op x0 x0)) x1) = (d5 x1)))
  have e282 : ∀ (x0 x1 : M), (op x0 x0) = (d5 (d1 (op x1 x1))) := fun x0 x1 => (((e254 x0 (op x1 x1)) : (op x0 x0) = (d5 (op (op x1 x1) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d5 h)) (e105 (op x1 x1) x1)) : (d5 (op (op x1 x1) (op x1 x1))) = (d5 (d1 (op x1 x1)))))
  have e565 : ∀ (x0 x1 : M), (d5 (d2 x0 x0)) = (i2 (op x1 x1)) := fun x0 x1 => ((((((congrArg (fun (h : M) => (d5 h)) (e36 x0).symm) : (d5 (d2 x0 x0)) = (d5 (op x0 (d1 x0)))).trans ((congrArg (fun (h : M) => (d5 (op x0 h))) (e270 x0 x1).symm) : (d5 (op x0 (d1 x0))) = (d5 (op x0 (op x0 (d5 (op x1 x1))))))).trans ((e280 x1 (op x0 (op x0 (d5 (op x1 x1))))).symm : (d5 (op x0 (op x0 (d5 (op x1 x1))))) = (op (d5 (op x1 x1)) (op x0 (op x0 (d5 (op x1 x1))))))).trans ((e28 (d5 (op x1 x1)) x0) : (op (d5 (op x1 x1)) (op x0 (op x0 (d5 (op x1 x1))))) = (d2 (d5 (op x1 x1)) x0))).trans ((e250 (op x1 x1) x0) : (d2 (d5 (op x1 x1)) x0) = (i2 (op x1 x1))))
  have e656 : ∀ (x0 x1 : M), (op x0 x0) = (d5 (d2 x1 x1)) := fun x0 x1 => ((((e18 (op x0 x0)).symm : (op x0 x0) = (i2 (d1 (op x0 x0)))).trans ((congrArg (fun (h : M) => (i2 h)) (e105 (op x0 x0) x0).symm) : (i2 (d1 (op x0 x0))) = (i2 (op (op x0 x0) (op x0 x0))))).trans ((e565 x1 (op x0 x0)).symm : (i2 (op (op x0 x0) (op x0 x0))) = (d5 (d2 x1 x1))))
  have e685 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 x1) := fun x0 x1 => ((((e166 x0 x0) : (op x0 x0) = (d3 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e656 x0 x1)) : (d3 (op x0 x0) x0) = (d3 (d5 (d2 x1 x1)) x0))).trans ((e237 (d2 x1 x1) x0) : (d3 (d5 (d2 x1 x1)) x0) = (d2 x1 x1)))
  have e750 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((((e282 x0 x0) : (op x0 x0) = (d5 (d1 (op x0 x0)))).trans ((congrArg (fun (h : M) => (d5 (d1 h))) (e685 x0 x1)) : (d5 (d1 (op x0 x0))) = (d5 (d1 (d2 x1 x1))))).trans ((congrArg (fun (h : M) => (d5 h)) (e96 x1 x1)) : (d5 (d1 (d2 x1 x1))) = (d5 (d3 x1 x1)))).trans ((e238 x1 x1) : (d5 (d3 x1 x1)) = x1))
  intro ua ub
  exact (e750 ua ua).symm.trans (e750 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x1 (op x1 x0))) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x0) x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x0) x1) (op x2 x1)))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x2 x0)))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 c900) (op c900 (op (op (op c900 c900) c900) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op c900 (op (op h c900) (op c900 c900))))) s2_4) : (op (op c900 c900) (op c900 (op (op (op c900 c900) c900) (op c900 c900)))) = (op (op c900 c900) (op c900 (op (op (op c901 c901) c900) (op c900 c900)))))).trans ((s2_3 c900 c901 c900) : (op (op c900 c900) (op c900 (op (op (op c901 c901) c900) (op c900 c900)))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x2 x0)))) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op h x0) (op x2 x0))))) (s4_6 x1).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op (op (i1 x1) (i1 x1)) x0) (op x2 x0))))).trans ((s4_5 x0 (i1 x1) x2) : (op (op x0 x0) (op x0 (op (op (op (i1 x1) (i1 x1)) x0) (op x2 x0)))) = (i1 x1)))
    have s4_21 : (i1 c900) = (i1 c901) := ((((s4_10 c910 c900 c900).symm : (i1 c900) = (op (op c910 c910) (op c910 (op (op c900 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op h (op c900 c910))))) s4_8) : (op (op c910 c910) (op c910 (op (op c900 c910) (op c900 c910)))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op c900 c910)))))).trans ((s4_10 c910 c901 c900) : (op (op c910 c910) (op c910 (op (op c901 c910) (op c900 c910)))) = (i1 c901)))
    have s4_26 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_21) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_21) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_26 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x2 x0)))) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e15 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op (op x0 x0) x3) (op (op x0 x0) x3)) x0) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (op (op h h) x0) (op x2 x0))), (e6 x0 h x2)⟩) (op x0 (op (op (op (op (op x0 x0) x3) (op (op x0 x0) x3)) x0) (op x2 x0))) x3 (e6 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 x0) x1) (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op (op (op x0 x0) x1) (op x0 x1))), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op x0 (op (op (op x1 x1) x0) (op x1 x0))) = (d1 x1 x0) := fun x0 x1 => ((e16 x1 x0).symm : (op x0 (op (op (op x1 x1) x0) (op x1 x0))) = (d1 x1 x0))
  have e18 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e16 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x1 x0))))).trans ((e6 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x1 x0)))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e16 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op x0 (op (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0) (op (op (op x0 x0) x1) x0)))).trans ((e15 x0 (op (op x0 x0) x1) x1) : (op x0 (op (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0) (op (op (op x0 x0) x1) x0))) = x1))
  have e21 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) (op x0 x3)) (op (op x0 x0) (op x0 x3))) x0) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(op (op (op h h) x0) (op x2 x0)), (e6 x0 h x2)⟩) (op (op (op (op (op x0 x0) (op x0 x3)) (op (op x0 x0) (op x0 x3))) x0) (op x2 x0)) x3 (e6 x0 (op (op x0 x0) (op x0 x3)) x2)
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x0) x1) (op x0 x1)) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) (op x0 x1)), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (e22 x1 x0)) : (op (op x0 x0) (op x0 (d2 x1 x0))) = (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x1 x0))))).trans ((e6 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op (op x1 x1) x0) (op x1 x0)))) = x1))
  have e25 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((e22 (op (op x0 x0) (op x0 x1)) x0) : (d2 (op (op x0 x0) (op x0 x1)) x0) = (op (op (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1))) x0) (op (op (op x0 x0) (op x0 x1)) x0))).trans ((e21 x0 (op (op x0 x0) (op x0 x1)) x1) : (op (op (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1))) x0) (op (op (op x0 x0) (op x0 x1)) x0)) = x1))
  have e37 : ∀ (x0 x1 : M), (op x0 (d1 x1 (i1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1 (i1 x0)))) (e7 x0).symm) : (op x0 (d1 x1 (i1 x0))) = (op (op (i1 x0) (i1 x0)) (d1 x1 (i1 x0)))).trans ((e18 (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (d1 x1 (i1 x0))) = x1))
  have e42 : ∀ (x0 x1 : M), (d1 (op x0 x1) (i1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x1) (i1 x0))) (e7 x0).symm) : (d1 (op x0 x1) (i1 x0)) = (d1 (op (op (i1 x0) (i1 x0)) x1) (i1 x0))).trans ((e19 (i1 x0) x1) : (d1 (op (op (i1 x0) (i1 x0)) x1) (i1 x0)) = x1))
  have e51 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e19 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op (op x0 x0) (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e24 x0 x1)) : (d1 (op (op x0 x0) (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  obtain ⟨d3, e53⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e53 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d3 x1 x0))
  have e55 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e53 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e25 x1 x0) : (d2 (op (op x1 x1) (op x1 x0)) x1) = x0))
  have e60 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) (op x2 x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((e25 x1 (op (op (op x0 x0) x1) (op x2 x1))).symm : (op (op (op x0 x0) x1) (op x2 x1)) = (d2 (op (op x1 x1) (op x1 (op (op (op x0 x0) x1) (op x2 x1)))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e6 x1 x0 x2)) : (d2 (op (op x1 x1) (op x1 (op (op (op x0 x0) x1) (op x2 x1)))) x1) = (d2 x0 x1)))
  have e73 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e54 x1 x0).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x1 x1) (op x1 x0)) x1)).trans ((e19 x1 (op x1 x0)) : (d1 (op (op x1 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e99 : ∀ (x0 x1 : M), (i2 x0 (d1 x0 (i1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d1 x0 (i1 x1)))) (e37 x1 x0).symm) : (i2 x0 (d1 x0 (i1 x1))) = (i2 (op x1 (d1 x0 (i1 x1))) (d1 x0 (i1 x1)))).trans ((e10 x1 (d1 x0 (i1 x1))) : (i2 (op x1 (d1 x0 (i1 x1))) (d1 x0 (i1 x1))) = x1))
  have e109 : ∀ (x0 x2 : M), (i1 (i2 x0 (d1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 (d1 x0 h))) (fun (h : M) => ⟨(i1 h), (e99 x0 h)⟩) (i1 (i2 x0 (d1 x0 x2))) x2 (e99 x0 (i2 x0 (d1 x0 x2)))
  have e110 : ∀ (x0 x1 : M), (i1 (i2 x0 (d1 x0 x1))) = x1 := fun x0 x1 => ((e109 x0 x1) : (i1 (i2 x0 (d1 x0 x1))) = x1)
  obtain ⟨d4, e113⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (i2 x0 (d1 x0 x0)) := ⟨fun x0 => (i2 x0 (d1 x0 x0)), fun x0 => rfl⟩
  have e115 : ∀ (x0 : M), (i1 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e113 x0)) : (i1 (d4 x0)) = (i1 (i2 x0 (d1 x0 x0)))).trans ((e110 x0 x0) : (i1 (i2 x0 (d1 x0 x0))) = x0))
  have e122 : ∀ (x0 : M), (op x0 x0) = (d4 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e115 x0).symm) : (op x0 x0) = (op x0 (i1 (d4 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d4 x0)))) (e115 x0).symm) : (op x0 (i1 (d4 x0))) = (op (i1 (d4 x0)) (i1 (d4 x0))))).trans ((e7 (d4 x0)) : (op (i1 (d4 x0)) (i1 (d4 x0))) = (d4 x0)))
  have e124 : ∀ (x0 x1 : M), (op (d4 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0) (d1 x1 h))) (e115 x0).symm) : (op (d4 x0) (d1 x1 x0)) = (op (d4 x0) (d1 x1 (i1 (d4 x0))))).trans ((e37 (d4 x0) x1) : (op (d4 x0) (d1 x1 (i1 (d4 x0)))) = x1))
  have e125 : ∀ (x0 x1 : M), (d1 (op (d4 x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op (d4 x0) x1) h)) (e115 x0).symm) : (d1 (op (d4 x0) x1) x0) = (d1 (op (d4 x0) x1) (i1 (d4 x0)))).trans ((e42 (d4 x0) x1) : (d1 (op (d4 x0) x1) (i1 (d4 x0))) = x1))
  have e142 : ∀ (x0 x1 : M), (op x0 (op (op (d4 x1) x0) (op x1 x0))) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (op x1 x0)))) (e122 x1).symm) : (op x0 (op (op (d4 x1) x0) (op x1 x0))) = (op x0 (op (op (op x1 x1) x0) (op x1 x0)))).trans ((e17 x0 x1) : (op x0 (op (op (op x1 x1) x0) (op x1 x0))) = (d1 x1 x0)))
  have e155 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d2 x0 x1))) (e51 x1 x0).symm) : (i2 (d1 x0 x1) (d2 x0 x1)) = (i2 (op x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e10 x1 (d2 x0 x1)) : (i2 (op x1 (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e160 : ∀ (x0 x1 : M), (op (d4 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0) h)) (e73 x1 x0).symm) : (op (d4 x0) (op x0 x1)) = (op (d4 x0) (d1 (d3 x1 x0) x0))).trans ((e124 x0 (d3 x1 x0)) : (op (d4 x0) (d1 (d3 x1 x0) x0)) = (d3 x1 x0)))
  have e164 : ∀ (x0 x1 : M), (i2 x0 (d2 (op (d4 x1) x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d2 (op (d4 x1) x0) x1))) (e125 x1 x0).symm) : (i2 x0 (d2 (op (d4 x1) x0) x1)) = (i2 (d1 (op (d4 x1) x0) x1) (d2 (op (d4 x1) x0) x1))).trans ((e155 (op (d4 x1) x0) x1) : (i2 (d1 (op (d4 x1) x0) x1) (d2 (op (d4 x1) x0) x1)) = x1))
  have e173 : ∀ (x0 x1 : M), (d3 (op (op (d4 x0) x1) (op x0 x1)) x1) = x0 := fun x0 x1 => ((((e160 x1 (op (op (d4 x0) x1) (op x0 x1))).symm : (d3 (op (op (d4 x0) x1) (op x0 x1)) x1) = (op (d4 x1) (op x1 (op (op (d4 x0) x1) (op x0 x1))))).trans ((congrArg (fun (h : M) => (op (d4 x1) h)) (e142 x1 x0)) : (op (d4 x1) (op x1 (op (op (d4 x0) x1) (op x0 x1)))) = (op (d4 x1) (d1 x0 x1)))).trans ((e124 x1 x0) : (op (d4 x1) (d1 x0 x1)) = x0))
  have e182 : ∀ (x0 x2 : M), (d2 (op (d4 (i2 x0 x2)) x0) (i2 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(d2 (op (d4 h) x0) h), (e164 x0 h)⟩) (d2 (op (d4 (i2 x0 x2)) x0) (i2 x0 x2)) x2 (e164 x0 (i2 x0 x2))
  obtain ⟨d5, e183⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 (op (d4 x0) x1) x0) := ⟨fun x0 x1 => (d2 (op (d4 x0) x1) x0), fun x0 x1 => rfl⟩
  have e186 : ∀ (x0 x1 : M), (d5 (i2 x0 x1) x0) = x1 := fun x0 x1 => (((e183 (i2 x0 x1) x0) : (d5 (i2 x0 x1) x0) = (d2 (op (d4 (i2 x0 x1)) x0) (i2 x0 x1))).trans ((e182 x0 x1) : (d2 (op (d4 (i2 x0 x1)) x0) (i2 x0 x1)) = x1))
  have e194 : ∀ (x0 x1 : M), (d5 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x0 x1))) (e10 x0 x1).symm) : (d5 x0 (op x0 x1)) = (d5 (i2 (op x0 x1) x1) (op x0 x1))).trans ((e186 (op x0 x1) x1) : (d5 (i2 (op x0 x1) x1) (op x0 x1)) = x1))
  obtain ⟨d7, e273⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (op (d4 x0) x1) (op x0 x1)) := ⟨fun x0 x1 => (op (op (d4 x0) x1) (op x0 x1)), fun x0 x1 => rfl⟩
  have e274 : ∀ (x0 x1 : M), (op (op (d4 x0) x1) (op x0 x1)) = (d7 x0 x1) := fun x0 x1 => ((e273 x0 x1).symm : (op (op (d4 x0) x1) (op x0 x1)) = (d7 x0 x1))
  have e275 : ∀ (x0 x1 : M), (d3 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e273 x0 x1)) : (d3 (d7 x0 x1) x1) = (d3 (op (op (d4 x0) x1) (op x0 x1)) x1)).trans ((e173 x0 x1) : (d3 (op (op (d4 x0) x1) (op x0 x1)) x1) = x0))
  have e297 : ∀ (x0 x1 : M), (d2 x0 x1) = (d7 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e275 x0 x1).symm) : (d2 x0 x1) = (d2 (d3 (d7 x0 x1) x1) x1)).trans ((e55 (d7 x0 x1) x1) : (d2 (d3 (d7 x0 x1) x1) x1) = (d7 x0 x1)))
  have e321 : ∀ (x0 x1 : M), (d5 (op (d4 x0) x1) (d7 x0 x1)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op (d4 x0) x1) h)) (e274 x0 x1).symm) : (d5 (op (d4 x0) x1) (d7 x0 x1)) = (d5 (op (d4 x0) x1) (op (op (d4 x0) x1) (op x0 x1)))).trans ((e194 (op (d4 x0) x1) (op x0 x1)) : (d5 (op (d4 x0) x1) (op (op (d4 x0) x1) (op x0 x1))) = (op x0 x1)))
  have e407 : ∀ (x0 x1 x2 : M), (op (op (d4 x0) x1) (op x2 x1)) = (d7 x0 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op h x1) (op x2 x1))) (e122 x0).symm) : (op (op (d4 x0) x1) (op x2 x1)) = (op (op (op x0 x0) x1) (op x2 x1))).trans ((e60 x0 x1 x2) : (op (op (op x0 x0) x1) (op x2 x1)) = (d2 x0 x1))).trans ((e297 x0 x1) : (d2 x0 x1) = (d7 x0 x1)))
  have e421 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e321 x0 x1).symm : (op x0 x1) = (d5 (op (d4 x0) x1) (d7 x0 x1))).trans ((congrArg (fun (h : M) => (d5 (op (d4 x0) x1) h)) (e407 x0 x1 x2).symm) : (d5 (op (d4 x0) x1) (d7 x0 x1)) = (d5 (op (d4 x0) x1) (op (op (d4 x0) x1) (op x2 x1))))).trans ((e194 (op (d4 x0) x1) (op x2 x1)) : (d5 (op (d4 x0) x1) (op (op (d4 x0) x1) (op x2 x1))) = (op x2 x1)))
  have e435 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e421 (i2 x2 x1) x1 x0).symm : (op x0 x1) = (op (i2 x2 x1) x1)).trans ((e9 x2 x1) : (op (i2 x2 x1) x1) = x2))
  intro ua ub
  exact (e435 ua ua ua).symm.trans (e435 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x0) x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

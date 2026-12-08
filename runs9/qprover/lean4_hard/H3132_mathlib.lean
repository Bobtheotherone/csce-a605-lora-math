import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x0 x2) x0) x0))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 c900) (op (op (op c900 c900) c900) (op (op (op c900 c900) c900) c900)))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op h c900) (op (op (op c900 c900) c900) c900)))) s2_4) : (op (op c900 c900) (op (op (op c900 c900) c900) (op (op (op c900 c900) c900) c900))) = (op (op c900 c900) (op (op (op c901 c901) c900) (op (op (op c900 c900) c900) c900))))).trans ((s2_3 c900 c901 c900) : (op (op c900 c900) (op (op (op c901 c901) c900) (op (op (op c900 c900) c900) c900))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x0 x2) x0) x0))) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op h x0) (op (op (op x0 x2) x0) x0)))) (s4_6 x1).symm) : (op (op x0 x0) (op (op x1 x0) (op (op (op x0 x2) x0) x0))) = (op (op x0 x0) (op (op (op (i1 x1) (i1 x1)) x0) (op (op (op x0 x2) x0) x0)))).trans ((s4_5 x0 (i1 x1) x2) : (op (op x0 x0) (op (op (op (i1 x1) (i1 x1)) x0) (op (op (op x0 x2) x0) x0))) = (i1 x1)))
    have s4_17 : (i1 c900) = (i1 c901) := ((((s4_10 c910 c900 c900).symm : (i1 c900) = (op (op c910 c910) (op (op c900 c910) (op (op (op c910 c900) c910) c910)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h (op (op (op c910 c900) c910) c910)))) s4_8) : (op (op c910 c910) (op (op c900 c910) (op (op (op c910 c900) c910) c910))) = (op (op c910 c910) (op (op c901 c910) (op (op (op c910 c900) c910) c910))))).trans ((s4_10 c910 c901 c900) : (op (op c910 c910) (op (op c901 c910) (op (op (op c910 c900) c910) c910))) = (i1 c901)))
    have s4_20 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_17) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_17) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_20 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x0 x2) x0) x0))) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) x3) (op (op x0 x0) x3)) x0) (op (op (op x0 x2) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op (op h h) x0) (op (op (op x0 x2) x0) x0)), (e6 x0 h x2)⟩) (op (op (op (op (op x0 x0) x3) (op (op x0 x0) x3)) x0) (op (op (op x0 x2) x0) x0)) x3 (e6 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) x1) (op (op (op x1 x0) x1) x1)) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) (op (op (op x1 x0) x1) x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e16 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x0 x1) x0) x0)))).trans ((e6 x0 x1 x1) : (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e16 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0) (op (op (op x0 (op (op x0 x0) x1)) x0) x0))).trans ((e15 x0 (op (op x0 x0) x1) x1) : (op (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0) (op (op (op x0 (op (op x0 x0) x1)) x0) x0)) = x1))
  have e32 : ∀ (x0 x1 : M), (op x0 (d1 x1 (i1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1 (i1 x0)))) (e7 x0).symm) : (op x0 (d1 x1 (i1 x0))) = (op (op (i1 x0) (i1 x0)) (d1 x1 (i1 x0)))).trans ((e18 (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (d1 x1 (i1 x0))) = x1))
  have e36 : ∀ (x0 x1 : M), (d1 (op x0 x1) (i1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x1) (i1 x0))) (e7 x0).symm) : (d1 (op x0 x1) (i1 x0)) = (d1 (op (op (i1 x0) (i1 x0)) x1) (i1 x0))).trans ((e19 (i1 x0) x1) : (d1 (op (op (i1 x0) (i1 x0)) x1) (i1 x0)) = x1))
  have e37 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((e19 x1 (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1))).symm : (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1)) = (d1 (op (op x1 x1) (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e6 x1 x0 x2)) : (d1 (op (op x1 x1) (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1))) x1) = (d1 x0 x1)))
  have e39 : ∀ (x0 x1 : M), (i2 x0 (d1 x0 (i1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d1 x0 (i1 x1)))) (e32 x1 x0).symm) : (i2 x0 (d1 x0 (i1 x1))) = (i2 (op x1 (d1 x0 (i1 x1))) (d1 x0 (i1 x1)))).trans ((e10 x1 (d1 x0 (i1 x1))) : (i2 (op x1 (d1 x0 (i1 x1))) (d1 x0 (i1 x1))) = x1))
  have e45 : ∀ (x0 x2 : M), (i1 (i2 x0 (d1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 (d1 x0 h))) (fun (h : M) => ⟨(i1 h), (e39 x0 h)⟩) (i1 (i2 x0 (d1 x0 x2))) x2 (e39 x0 (i2 x0 (d1 x0 x2)))
  have e46 : ∀ (x0 x1 : M), (i1 (i2 x0 (d1 x0 x1))) = x1 := fun x0 x1 => ((e45 x0 x1) : (i1 (i2 x0 (d1 x0 x1))) = x1)
  have e47 : ∀ (x0 x2 : M), (i2 x0 (d1 x0 (i1 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(i2 x0 (d1 x0 h)), (e46 x0 h)⟩) (i2 x0 (d1 x0 (i1 x2))) x2 (e46 x0 (i1 x2))
  obtain ⟨d2, e48⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (i2 x0 (d1 x0 x0)) := ⟨fun x0 => (i2 x0 (d1 x0 x0)), fun x0 => rfl⟩
  have e50 : ∀ (x0 : M), (i1 (d2 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e48 x0)) : (i1 (d2 x0)) = (i1 (i2 x0 (d1 x0 x0)))).trans ((e46 x0 x0) : (i1 (i2 x0 (d1 x0 x0))) = x0))
  have e51 : ∀ (x0 : M), (d2 (i1 x0)) = x0 := fun x0 => (((e48 (i1 x0)) : (d2 (i1 x0)) = (i2 (i1 x0) (d1 (i1 x0) (i1 x0)))).trans ((e47 (i1 x0) x0) : (i2 (i1 x0) (d1 (i1 x0) (i1 x0))) = x0))
  have e57 : ∀ (x0 : M), (op x0 x0) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e50 x0).symm) : (op x0 x0) = (op x0 (i1 (d2 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d2 x0)))) (e50 x0).symm) : (op x0 (i1 (d2 x0))) = (op (i1 (d2 x0)) (i1 (d2 x0))))).trans ((e7 (d2 x0)) : (op (i1 (d2 x0)) (i1 (d2 x0))) = (d2 x0)))
  have e59 : ∀ (x0 x1 : M), (op (d2 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0) (d1 x1 h))) (e50 x0).symm) : (op (d2 x0) (d1 x1 x0)) = (op (d2 x0) (d1 x1 (i1 (d2 x0))))).trans ((e32 (d2 x0) x1) : (op (d2 x0) (d1 x1 (i1 (d2 x0)))) = x1))
  have e64 : ∀ (x0 : M), (d1 (d2 x0) (i1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h (i1 x0))) (e57 x0).symm) : (d1 (d2 x0) (i1 x0)) = (d1 (op x0 x0) (i1 x0))).trans ((e36 x0 x0) : (d1 (op x0 x0) (i1 x0)) = x0))
  have e66 : ∀ (x0 : M), (d1 (d2 (d2 x0)) x0) = (d2 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 (d2 (d2 x0)) h)) (e50 x0).symm) : (d1 (d2 (d2 x0)) x0) = (d1 (d2 (d2 x0)) (i1 (d2 x0)))).trans ((e64 (d2 x0)) : (d1 (d2 (d2 x0)) (i1 (d2 x0))) = (d2 x0)))
  have e99 : ∀ (x0 x1 x2 : M), (op (op (d2 x0) x1) (op (op (op x1 x2) x1) x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op (op (op x1 x2) x1) x1))) (e57 x0).symm) : (op (op (d2 x0) x1) (op (op (op x1 x2) x1) x1)) = (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1))).trans ((e37 x0 x1 x2) : (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1)) = (d1 x0 x1)))
  have e103 : ∀ (x0 x1 x2 : M), (op (op (d2 x0) x1) (op (op x2 x1) x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0) x1) (op (op h x1) x1))) (e32 x1 x2).symm) : (op (op (d2 x0) x1) (op (op x2 x1) x1)) = (op (op (d2 x0) x1) (op (op (op x1 (d1 x2 (i1 x1))) x1) x1))).trans ((e99 x0 x1 (d1 x2 (i1 x1))) : (op (op (d2 x0) x1) (op (op (op x1 (d1 x2 (i1 x1))) x1) x1)) = (d1 x0 x1)))
  have e112 : ∀ (x0 x1 x2 : M), (op (op (d2 x0) x1) (op x2 x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0) x1) (op h x1))) (e9 x2 x1).symm) : (op (op (d2 x0) x1) (op x2 x1)) = (op (op (d2 x0) x1) (op (op (i2 x2 x1) x1) x1))).trans ((e103 x0 x1 (i2 x2 x1)) : (op (op (d2 x0) x1) (op (op (i2 x2 x1) x1) x1)) = (d1 x0 x1)))
  have e129 : ∀ (x0 x1 : M), (d2 (op (d2 x0) x1)) = (d1 x0 x1) := fun x0 x1 => (((e57 (op (d2 x0) x1)).symm : (d2 (op (d2 x0) x1)) = (op (op (d2 x0) x1) (op (d2 x0) x1))).trans ((e112 x0 x1 (d2 x0)) : (op (op (d2 x0) x1) (op (d2 x0) x1)) = (d1 x0 x1)))
  have e135 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x0)) = (d2 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 x0 (d1 x1 h))) (e50 x0).symm) : (d1 x0 (d1 x1 x0)) = (d1 x0 (d1 x1 (i1 (d2 x0))))).trans ((e129 x0 (d1 x1 (i1 (d2 x0)))).symm : (d1 x0 (d1 x1 (i1 (d2 x0)))) = (d2 (op (d2 x0) (d1 x1 (i1 (d2 x0))))))).trans ((congrArg (fun (h : M) => (d2 h)) (e32 (d2 x0) x1)) : (d2 (op (d2 x0) (d1 x1 (i1 (d2 x0))))) = (d2 x1)))
  have e148 : ∀ (x0 : M), (d1 (i1 x0) x0) = (d2 (d2 x0)) := fun x0 => (((congrArg (fun (h : M) => (d1 (i1 x0) h)) (e64 x0).symm) : (d1 (i1 x0) x0) = (d1 (i1 x0) (d1 (d2 x0) (i1 x0)))).trans ((e135 (i1 x0) (d2 x0)) : (d1 (i1 x0) (d1 (d2 x0) (i1 x0))) = (d2 (d2 x0))))
  have e160 : ∀ (x0 : M), (d1 x0 (d2 (d2 x0))) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d1 x0 h)) (e148 x0).symm) : (d1 x0 (d2 (d2 x0))) = (d1 x0 (d1 (i1 x0) x0))).trans ((e135 x0 (i1 x0)) : (d1 x0 (d1 (i1 x0) x0)) = (d2 (i1 x0)))).trans ((e51 x0) : (d2 (i1 x0)) = x0))
  have e162 : ∀ (x0 : M), (op (d2 (d2 (d2 x0))) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (d2 (d2 (d2 x0))) h)) (e160 x0).symm) : (op (d2 (d2 (d2 x0))) x0) = (op (d2 (d2 (d2 x0))) (d1 x0 (d2 (d2 x0))))).trans ((e59 (d2 (d2 x0)) x0) : (op (d2 (d2 (d2 x0))) (d1 x0 (d2 (d2 x0)))) = x0))
  have e178 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d2 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x1 x0))) (e162 x0).symm) : (op x0 (op x1 x0)) = (op (op (d2 (d2 (d2 x0))) x0) (op x1 x0))).trans ((e112 (d2 (d2 x0)) x0 x1) : (op (op (d2 (d2 (d2 x0))) x0) (op x1 x0)) = (d1 (d2 (d2 x0)) x0))).trans ((e66 x0) : (d1 (d2 (d2 x0)) x0) = (d2 x0)))
  have e199 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e9 x1 x0).symm) : (op x0 x1) = (op x0 (op (i2 x1 x0) x0))).trans ((e178 x0 (i2 x1 x0)) : (op x0 (op (i2 x1 x0) x0)) = (d2 x0)))
  have e202 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => ((((e36 x1 (op x0 x1)).symm : (op x0 x1) = (d1 (op x1 (op x0 x1)) (i1 x1))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1))) (e178 x1 x0)) : (d1 (op x1 (op x0 x1)) (i1 x1)) = (d1 (d2 x1) (i1 x1)))).trans ((e64 x1) : (d1 (d2 x1) (i1 x1)) = x1))
  have e213 : ∀ (x0 : M), (d2 x0) = x0 := fun x0 => (((e57 x0).symm : (d2 x0) = (op x0 x0)).trans ((e202 x0 x0) : (op x0 x0) = x0))
  have e216 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e202 x1 x0).symm : x0 = (op x1 x0)).trans ((e199 x1 x0) : (op x1 x0) = (d2 x1))).trans ((e213 x1) : (d2 x1) = x1))
  intro ua ub
  exact (e216 ua ua).symm.trans (e216 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x0) x1) (op (op (op x1 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

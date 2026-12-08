import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) x1) x1) x0) (op x1 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) x1) x1) x0) (op x1 x2)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op (op c910 c900) c910) c910) c900) = (op (op (op (op c910 c901) c910) c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) x1) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) x0) x0) x1) (op x0 x2)) = x1)
    have s2_4 : (op (op (op (op c910 c900) c910) c910) c900) = (op (op (op (op c910 c901) c910) c910) c901) := (hyp : (op (op (op (op c910 c900) c910) c910) c900) = (op (op (op (op c910 c901) c910) c910) c901))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c910) c910) c900) (op c910 c900))).trans ((congrArg (fun (h : M) => (op h (op c910 c900))) s2_4) : (op (op (op (op (op c910 c900) c910) c910) c900) (op c910 c900)) = (op (op (op (op (op c910 c901) c910) c910) c901) (op c910 c900)))).trans ((s2_3 c910 c901 c900) : (op (op (op (op (op c910 c901) c910) c910) c901) (op c910 c900)) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (op x1 (i1 x2 x1)) x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x1 x0) x1) x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x1 x0) x1) x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op (op x1 x0) x1) x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op (op x1 x0) x1) x1) x0) x1) x0 (e2 x1 (op (op (op (op x1 x0) x1) x1) x0))
  have j4 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) x1) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) x0) x0) x1) (op x0 x2)) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (op (op x0 (i1 x1 x0)) x0) x0) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op (op (op x0 (i1 x1 x0)) x0) x0) (i1 x1 x0)) = x1)
    have s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (s4_6 x1 x0).symm) : (op x0 (op x1 x2)) = (op (op (op (op (op x1 (i1 x0 x1)) x1) x1) (i1 x0 x1)) (op x1 x2))).trans ((s4_5 x1 (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) x1) x1) (i1 x0 x1)) (op x1 x2)) = (i1 x0 x1)))
    have s4_23 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 x2)) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_16 x1 x2 x0).symm) : (op x0 (i1 x1 x2)) = (op x0 (op x1 (op x2 x0)))).trans ((s4_16 x0 x1 (op x2 x0)) : (op x0 (op x1 (op x2 x0))) = (i1 x0 x1)))
    have s4_27 : (i1 c900 c900) = (i1 c901 c901) := ((((s4_16 c900 c900 c900).symm : (i1 c900 c900) = (op c900 (op c900 c900))).trans (s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))).trans ((s4_16 c901 c901 c901) : (op c901 (op c901 c901)) = (i1 c901 c901)))
    have s4_28 : ∀ (x0 : M), (i1 x0 c900) = (i1 x0 c901) := fun x0 => ((((s4_23 x0 c900 c900).symm : (i1 x0 c900) = (op x0 (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op x0 h)) s4_27) : (op x0 (i1 c900 c900)) = (op x0 (i1 c901 c901)))).trans ((s4_23 x0 c901 c901) : (op x0 (i1 c901 c901)) = (i1 x0 c901)))
    have s4_34 : ∀ (x0 x1 : M), (i1 (op (op (i1 x0 x1) x0) x0) x1) = x1 := fun x0 x1 => ((((s4_23 (op (op (i1 x0 x1) x0) x0) x1 x0).symm : (i1 (op (op (i1 x0 x1) x0) x0) x1) = (op (op (op (i1 x0 x1) x0) x0) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (op (op (op h x0) x0) (i1 x1 x0))) (s4_23 x0 x1 x0).symm) : (op (op (op (i1 x0 x1) x0) x0) (i1 x1 x0)) = (op (op (op (op x0 (i1 x1 x0)) x0) x0) (i1 x1 x0)))).trans ((s4_6 x0 x1) : (op (op (op (op x0 (i1 x1 x0)) x0) x0) (i1 x1 x0)) = x1))
    have s4_39 : c900 = c901 := (((((s4_34 c900 c900).symm : c900 = (i1 (op (op (i1 c900 c900) c900) c900) c900)).trans ((s4_28 (op (op (i1 c900 c900) c900) c900)) : (i1 (op (op (i1 c900 c900) c900) c900) c900) = (i1 (op (op (i1 c900 c900) c900) c900) c901))).trans ((congrArg (fun (h : M) => (i1 (op (op h c900) c900) c901)) (s4_28 c900)) : (i1 (op (op (i1 c900 c900) c900) c900) c901) = (i1 (op (op (i1 c900 c901) c900) c900) c901))).trans ((s4_34 c900 c901) : (i1 (op (op (i1 c900 c901) c900) c900) c901) = c901))
    exact (s4_39 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => j4 (i2 (op x0 (op x0 x0))) x0 (e4 (op x0 (op x0 x0)))
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) x1) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) x0) x0) x1) (op x0 x2)) = x1)
  have e14 : ∀ (x0 x1 : M), (i1 (op (op (op (op x0 x1) x0) x0) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op (op (op x0 x1) x0) x0) x1) x0) = x1)
  have e16 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => ((e5 x0) : (i2 (op x0 (op x0 x0))) = x0)
  have e23 : ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i2 h)) (fun (h : M) => ⟨(op h (op h h)), (e16 h)⟩) (op (i2 x1) (op (i2 x1) (i2 x1))) x1 (e16 (i2 x1))
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e25 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e24 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e26 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e24 x0)) : (i2 (d1 x0)) = (i2 (op x0 (op x0 x0)))).trans ((e16 x0) : (i2 (op x0 (op x0 x0))) = x0))
  have e27 : ∀ (x0 : M), (d1 (i2 x0)) = x0 := fun x0 => (((e24 (i2 x0)) : (d1 (i2 x0)) = (op (i2 x0) (op (i2 x0) (i2 x0)))).trans ((e23 x0) : (op (i2 x0) (op (i2 x0) (i2 x0))) = x0))
  have e50 : ∀ (x0 x2 : M), (op (op (op (op x0 (i1 x2 x0)) x0) x0) (i1 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) x0) x0) h), (e14 x0 h)⟩) (op (op (op (op x0 (i1 x2 x0)) x0) x0) (i1 x2 x0)) x2 (e14 x0 (i1 x2 x0))
  obtain ⟨d2, e51⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x1) x1) x0) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) x1) x0), fun x0 x1 => rfl⟩
  have e52 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x0) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e51 x1 x0).symm : (op (op (op (op x0 x1) x0) x0) x1) = (d2 x1 x0))
  have e53 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e51 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op (op (op (op x1 x0) x1) x1) x0) x1)).trans ((e14 x1 x0) : (i1 (op (op (op (op x1 x0) x1) x1) x0) x1) = x0))
  have e54 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e51 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (op (op (op (op x1 (i1 x0 x1)) x1) x1) (i1 x0 x1))).trans ((e50 x1 x0) : (op (op (op (op x1 (i1 x0 x1)) x1) x1) (i1 x0 x1)) = x0))
  have e70 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e52 x1 x0).symm) : (op (d2 x0 x1) (op x1 x2)) = (op (op (op (op (op x1 x0) x1) x1) x0) (op x1 x2))).trans ((e12 x1 x0 x2) : (op (op (op (op (op x1 x0) x1) x1) x0) (op x1 x2)) = x0))
  have e71 : ∀ (x1 x2 x3 : M), (d2 (op x3 (op x1 x2)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x2))) (fun (h : M) => ⟨(d2 h x1), (e70 h x1 x2)⟩) (d2 (op x3 (op x1 x2)) x1) x3 (e70 (op x3 (op x1 x2)) x1 x2)
  have e72 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => ((e71 x1 x2 x0) : (d2 (op x0 (op x1 x2)) x1) = x0)
  have e73 : ∀ (x0 x1 : M), (op (d2 x0 x1) (d1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e25 x1).symm) : (op (d2 x0 x1) (d1 x1)) = (op (d2 x0 x1) (op x1 (op x1 x1)))).trans ((e70 x0 x1 (op x1 x1)) : (op (d2 x0 x1) (op x1 (op x1 x1))) = x0))
  have e81 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e54 x0 x1).symm) : (op x0 (op x1 x2)) = (op (d2 (i1 x0 x1) x1) (op x1 x2))).trans ((e70 (i1 x0 x1) x1 x2) : (op (d2 (i1 x0 x1) x1) (op x1 x2)) = (i1 x0 x1)))
  have e84 : ∀ (x0 x1 x2 : M), (op (d2 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 (d2 x1 x2)) h)) (e70 x1 x2 x0).symm) : (op (d2 x0 (d2 x1 x2)) x1) = (op (d2 x0 (d2 x1 x2)) (op (d2 x1 x2) (op x2 x0)))).trans ((e70 x0 (d2 x1 x2) (op x2 x0)) : (op (d2 x0 (d2 x1 x2)) (op (d2 x1 x2) (op x2 x0))) = x0))
  have e86 : ∀ (x0 : M), (d2 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e25 x0).symm) : (d2 (d1 x0) x0) = (d2 (op x0 (op x0 x0)) x0)).trans ((e72 x0 x0 x0) : (d2 (op x0 (op x0 x0)) x0) = x0))
  have e96 : ∀ (x0 : M), (d2 x0 (i2 x0)) = (i2 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h (i2 x0))) (e27 x0).symm) : (d2 x0 (i2 x0)) = (d2 (d1 (i2 x0)) (i2 x0))).trans ((e86 (i2 x0)) : (d2 (d1 (i2 x0)) (i2 x0)) = (i2 x0)))
  have e98 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 x1))) (e86 x0).symm) : (op x0 (op x0 x1)) = (op (d2 (d1 x0) x0) (op x0 x1))).trans ((e70 (d1 x0) x0 x1) : (op (d2 (d1 x0) x0) (op x0 x1)) = (d1 x0)))
  have e101 : ∀ (x0 x1 : M), (op (d2 x0 (i2 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 (i2 x1)) h)) (e27 x1).symm) : (op (d2 x0 (i2 x1)) x1) = (op (d2 x0 (i2 x1)) (d1 (i2 x1)))).trans ((e73 x0 (i2 x1)) : (op (d2 x0 (i2 x1)) (d1 (i2 x1))) = x0))
  have e103 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e54 x0 x1).symm) : (op x0 (d1 x1)) = (op (d2 (i1 x0 x1) x1) (d1 x1))).trans ((e73 (i1 x0 x1) x1) : (op (d2 (i1 x0 x1) x1) (d1 x1)) = (i1 x0 x1)))
  have e106 : ∀ (x0 : M), (op x0 (d1 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (d1 x0))) (e86 x0).symm) : (op x0 (d1 x0)) = (op (d2 (d1 x0) x0) (d1 x0))).trans ((e73 (d1 x0) x0) : (op (d2 (d1 x0) x0) (d1 x0)) = (d1 x0)))
  have e112 : ∀ (x0 : M), (op (op (op (d1 x0) x0) x0) (d1 x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op (op (op h x0) x0) (d1 x0))) (e106 x0).symm) : (op (op (op (d1 x0) x0) x0) (d1 x0)) = (op (op (op (op x0 (d1 x0)) x0) x0) (d1 x0))).trans ((e52 x0 (d1 x0)) : (op (op (op (op x0 (d1 x0)) x0) x0) (d1 x0)) = (d2 (d1 x0) x0))).trans ((e86 x0) : (d2 (d1 x0) x0) = x0))
  have e117 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = (d1 (d2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e70 x0 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (op (d2 x0 x1) (op x1 x0)))).trans ((e98 (d2 x0 x1) (op x1 x0)) : (op (d2 x0 x1) (op (d2 x0 x1) (op x1 x0))) = (d1 (d2 x0 x1))))
  have e123 : ∀ (x0 x1 x2 : M), (d2 x0 (i2 (op x1 x2))) = (d2 x0 x1) := fun x0 x1 x2 => (((e72 (d2 x0 (i2 (op x1 x2))) x1 x2).symm : (d2 x0 (i2 (op x1 x2))) = (d2 (op (d2 x0 (i2 (op x1 x2))) (op x1 x2)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e101 x0 (op x1 x2))) : (d2 (op (d2 x0 (i2 (op x1 x2))) (op x1 x2)) x1) = (d2 x0 x1)))
  have e152 : ∀ (x0 x1 x2 : M), (i1 x0 (d2 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e84 (i1 x0 (d2 x1 x2)) x1 x2).symm : (i1 x0 (d2 x1 x2)) = (op (d2 (i1 x0 (d2 x1 x2)) (d2 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e54 x0 (d2 x1 x2))) : (op (d2 (i1 x0 (d2 x1 x2)) (d2 x1 x2)) x1) = (op x0 x1)))
  have e221 : ∀ (x0 : M), (i1 (op (op (d1 x0) x0) x0) x0) = x0 := fun x0 => (((e103 (op (op (d1 x0) x0) x0) x0).symm : (i1 (op (op (d1 x0) x0) x0) x0) = (op (op (op (d1 x0) x0) x0) (d1 x0))).trans ((e112 x0) : (op (op (op (d1 x0) x0) x0) (d1 x0)) = x0))
  have e222 : ∀ (x0 : M), (op (op (d1 x0) x0) x0) = (d2 x0 x0) := fun x0 => (((e54 (op (op (d1 x0) x0) x0) x0).symm : (op (op (d1 x0) x0) x0) = (d2 (i1 (op (op (d1 x0) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e221 x0)) : (d2 (i1 (op (op (d1 x0) x0) x0) x0) x0) = (d2 x0 x0)))
  have e236 : ∀ (x0 x1 : M), (i1 x0 (op (d1 x1) x1)) = (op x0 (d2 x1 x1)) := fun x0 x1 => (((e81 x0 (op (d1 x1) x1) x1).symm : (i1 x0 (op (d1 x1) x1)) = (op x0 (op (op (d1 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e222 x1)) : (op x0 (op (op (d1 x1) x1) x1)) = (op x0 (d2 x1 x1))))
  have e267 : ∀ (x0 x1 : M), (op (d2 x0 (op (d1 x1) x1)) (d2 x1 x1)) = x0 := fun x0 x1 => (((e236 (d2 x0 (op (d1 x1) x1)) x1).symm : (op (d2 x0 (op (d1 x1) x1)) (d2 x1 x1)) = (i1 (d2 x0 (op (d1 x1) x1)) (op (d1 x1) x1))).trans ((e53 x0 (op (d1 x1) x1)) : (i1 (d2 x0 (op (d1 x1) x1)) (op (d1 x1) x1)) = x0))
  obtain ⟨d3, e277⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 x0 (op (d1 x1) x1)) := ⟨fun x0 x1 => (d2 x0 (op (d1 x1) x1)), fun x0 x1 => rfl⟩
  have e278 : ∀ (x0 x1 : M), (d2 x0 (op (d1 x1) x1)) = (d3 x0 x1) := fun x0 x1 => ((e277 x0 x1).symm : (d2 x0 (op (d1 x1) x1)) = (d3 x0 x1))
  have e279 : ∀ (x0 x1 : M), (op (d3 x0 x1) (d2 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1 x1))) (e277 x0 x1)) : (op (d3 x0 x1) (d2 x1 x1)) = (op (d2 x0 (op (d1 x1) x1)) (d2 x1 x1))).trans ((e267 x0 x1) : (op (d2 x0 (op (d1 x1) x1)) (d2 x1 x1)) = x0))
  have e296 : ∀ (x0 x1 x2 : M), (d2 x0 (d3 x1 x2)) = (d2 x0 (i2 x1)) := fun x0 x1 x2 => (((e123 x0 (d3 x1 x2) (d2 x2 x2)).symm : (d2 x0 (d3 x1 x2)) = (d2 x0 (i2 (op (d3 x1 x2) (d2 x2 x2))))).trans ((congrArg (fun (h : M) => (d2 x0 (i2 h))) (e279 x1 x2)) : (d2 x0 (i2 (op (d3 x1 x2) (d2 x2 x2)))) = (d2 x0 (i2 x1))))
  have e317 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = (d1 (d3 x0 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x0)) (e278 x0 x1).symm) : (op (d3 x0 x1) x0) = (op (d2 x0 (op (d1 x1) x1)) x0)).trans ((e117 x0 (op (d1 x1) x1)) : (op (d2 x0 (op (d1 x1) x1)) x0) = (d1 (d2 x0 (op (d1 x1) x1))))).trans ((congrArg (fun (h : M) => (d1 h)) (e278 x0 x1)) : (d1 (d2 x0 (op (d1 x1) x1))) = (d1 (d3 x0 x1))))
  have e371 : ∀ (x0 x1 : M), (d3 x0 x1) = (i2 x0) := fun x0 x1 => ((((((((e101 (d3 x0 x1) x0).symm : (d3 x0 x1) = (op (d2 (d3 x0 x1) (i2 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e296 (d3 x0 x1) x0 x1).symm) : (op (d2 (d3 x0 x1) (i2 x0)) x0) = (op (d2 (d3 x0 x1) (d3 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e222 (d3 x0 x1)).symm) : (op (d2 (d3 x0 x1) (d3 x0 x1)) x0) = (op (op (op (d1 (d3 x0 x1)) (d3 x0 x1)) (d3 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (op (op (op h (d3 x0 x1)) (d3 x0 x1)) x0)) (e317 x0 x1).symm) : (op (op (op (d1 (d3 x0 x1)) (d3 x0 x1)) (d3 x0 x1)) x0) = (op (op (op (op (d3 x0 x1) x0) (d3 x0 x1)) (d3 x0 x1)) x0))).trans ((e52 (d3 x0 x1) x0) : (op (op (op (op (d3 x0 x1) x0) (d3 x0 x1)) (d3 x0 x1)) x0) = (d2 x0 (d3 x0 x1)))).trans ((e296 x0 x0 x1) : (d2 x0 (d3 x0 x1)) = (d2 x0 (i2 x0)))).trans ((e96 x0) : (d2 x0 (i2 x0)) = (i2 x0)))
  have e375 : ∀ (x0 x1 : M), (op (i2 x0) (d2 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1 x1))) (e371 x0 x1).symm) : (op (i2 x0) (d2 x1 x1)) = (op (d3 x0 x1) (d2 x1 x1))).trans ((e279 x0 x1) : (op (d3 x0 x1) (d2 x1 x1)) = x0))
  have e378 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1 x1))) (e26 x0).symm) : (op x0 (d2 x1 x1)) = (op (i2 (d1 x0)) (d2 x1 x1))).trans ((e375 (d1 x0) x1) : (op (i2 (d1 x0)) (d2 x1 x1)) = (d1 x0)))
  have e383 : ∀ (x0 x1 : M), (op (i2 x0) (i2 (op (d1 x1) x1))) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (i2 x0) h)) (e371 (op (d1 x1) x1) x1).symm) : (op (i2 x0) (i2 (op (d1 x1) x1))) = (op (i2 x0) (d3 (op (d1 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op (i2 x0) h)) (e278 (op (d1 x1) x1) x1).symm) : (op (i2 x0) (d3 (op (d1 x1) x1) x1)) = (op (i2 x0) (d2 (op (d1 x1) x1) (op (d1 x1) x1))))).trans ((e375 x0 (op (d1 x1) x1)) : (op (i2 x0) (d2 (op (d1 x1) x1) (op (d1 x1) x1))) = x0))
  have e398 : ∀ (x0 x1 : M), (d1 (d2 x0 x0)) = (d2 (d2 x1 x1) x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (d1 h)) (e222 x0).symm) : (d1 (d2 x0 x0)) = (d1 (op (op (d1 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d1 (op (op h x0) x0))) (e378 x0 x1).symm) : (d1 (op (op (d1 x0) x0) x0)) = (d1 (op (op (op x0 (d2 x1 x1)) x0) x0)))).trans ((e378 (op (op (op x0 (d2 x1 x1)) x0) x0) x1).symm : (d1 (op (op (op x0 (d2 x1 x1)) x0) x0)) = (op (op (op (op x0 (d2 x1 x1)) x0) x0) (d2 x1 x1)))).trans ((e52 x0 (d2 x1 x1)) : (op (op (op (op x0 (d2 x1 x1)) x0) x0) (d2 x1 x1)) = (d2 (d2 x1 x1) x0)))
  have e416 : ∀ (x0 x1 : M), (op (i2 x0) x1) = x0 := fun x0 x1 => ((((((e152 (i2 x0) x1 x1).symm : (op (i2 x0) x1) = (i1 (i2 x0) (d2 x1 x1))).trans ((e103 (i2 x0) (d2 x1 x1)).symm : (i1 (i2 x0) (d2 x1 x1)) = (op (i2 x0) (d1 (d2 x1 x1))))).trans ((congrArg (fun (h : M) => (op (i2 x0) h)) (e26 (d1 (d2 x1 x1))).symm) : (op (i2 x0) (d1 (d2 x1 x1))) = (op (i2 x0) (i2 (d1 (d1 (d2 x1 x1))))))).trans ((congrArg (fun (h : M) => (op (i2 x0) (i2 h))) (e378 (d1 (d2 x1 x1)) x1).symm) : (op (i2 x0) (i2 (d1 (d1 (d2 x1 x1))))) = (op (i2 x0) (i2 (op (d1 (d2 x1 x1)) (d2 x1 x1)))))).trans ((e383 x0 (d2 x1 x1)) : (op (i2 x0) (i2 (op (d1 (d2 x1 x1)) (d2 x1 x1)))) = x0))
  have e417 : ∀ (x1 x2 : M), (i2 (op x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(i2 h), (e416 h x1)⟩) (i2 (op x2 x1)) x2 (e416 (op x2 x1) x1)
  have e418 : ∀ (x0 x1 : M), (i2 (op x0 x1)) = x0 := fun x0 x1 => ((e417 x1 x0) : (i2 (op x0 x1)) = x0)
  have e419 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e26 x0).symm) : (op x0 x1) = (op (i2 (d1 x0)) x1)).trans ((e416 (d1 x0) x1) : (op (i2 (d1 x0)) x1) = (d1 x0)))
  have e421 : ∀ (x0 x1 : M), (i1 (i2 x0) x1) = x0 := fun x0 x1 => (((e103 (i2 x0) x1).symm : (i1 (i2 x0) x1) = (op (i2 x0) (d1 x1))).trans ((e416 x0 (d1 x1)) : (op (i2 x0) (d1 x1)) = x0))
  have e427 : ∀ (x0 : M), (op (d1 x0) x0) = (i2 (d2 x0 x0)) := fun x0 => (((e418 (op (d1 x0) x0) x0).symm : (op (d1 x0) x0) = (i2 (op (op (d1 x0) x0) x0))).trans ((congrArg (fun (h : M) => (i2 h)) (e222 x0)) : (i2 (op (op (d1 x0) x0) x0)) = (i2 (d2 x0 x0))))
  have e433 : ∀ (x0 x1 : M), (d2 x0 x1) = (i2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e421 x0 x1).symm) : (d2 x0 x1) = (d2 (i1 (i2 x0) x1) x1)).trans ((e54 (i2 x0) x1) : (d2 (i1 (i2 x0) x1) x1) = (i2 x0)))
  have e437 : ∀ (x0 : M), (i2 (i2 x0)) = (d1 (d1 x0)) := fun x0 => ((((congrArg (fun (h : M) => (i2 h)) (e433 x0 x0).symm) : (i2 (i2 x0)) = (i2 (d2 x0 x0))).trans ((e427 x0).symm : (i2 (d2 x0 x0)) = (op (d1 x0) x0))).trans ((e419 (d1 x0) x0) : (op (d1 x0) x0) = (d1 (d1 x0))))
  have e439 : ∀ (x0 x1 : M), (d1 (d1 x0)) = x1 := fun x0 x1 => (((((((e437 x0).symm : (d1 (d1 x0)) = (i2 (i2 x0))).trans ((e433 (i2 x0) x1).symm : (i2 (i2 x0)) = (d2 (i2 x0) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e433 x0 x0).symm) : (d2 (i2 x0) x1) = (d2 (d2 x0 x0) x1))).trans ((e398 x1 x0).symm : (d2 (d2 x0 x0) x1) = (d1 (d2 x1 x1)))).trans ((congrArg (fun (h : M) => (d1 h)) (e433 x1 x1)) : (d1 (d2 x1 x1)) = (d1 (i2 x1)))).trans ((e27 x1) : (d1 (i2 x1)) = x1))
  intro ua ub
  exact (e439 ua ua).symm.trans (e439 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) x1) x1) x0) (op x1 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

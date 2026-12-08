import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 (op x0 x1)) x0) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 (op x0 x1)) x0) (op x2 x2))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 (op c900 c910)) c900) = (op (op c910 (op c901 c910)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 (op x1 x0)) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 (op x1 x0)) x1) (op x2 x2))) = x1)
    have s2_4 : (op (op c910 (op c900 c910)) c900) = (op (op c910 (op c901 c910)) c901) := (hyp : (op (op c910 (op c900 c910)) c900) = (op (op c910 (op c901 c910)) c901))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op (op c910 (op c900 c910)) c900) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 c900)))) s2_4) : (op c910 (op (op (op c910 (op c900 c910)) c900) (op c900 c900))) = (op c910 (op (op (op c910 (op c901 c910)) c901) (op c900 c900))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op (op c910 (op c901 c910)) c901) (op c900 c900))) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (op (i1 x2 x1) x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x0 x1)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 (op x0 x1)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 (op x0 x1)) x0) x1) x0 (e2 x1 (op (op x1 (op x0 x1)) x0))
  have j4 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 (op x1 x0)) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 (op x1 x0)) x1) (op x2 x2))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op x0 (op (i1 x1 x0) x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (op (i1 x1 x0) x0)) (i1 x1 x0)) = x1)
    have s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x2))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x2)))) (s4_6 x0 x1).symm) : (op x0 (op x1 (op x2 x2))) = (op x0 (op (op (op x0 (op (i1 x1 x0) x0)) (i1 x1 x0)) (op x2 x2)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op x0 (op (op (op x0 (op (i1 x1 x0) x0)) (i1 x1 x0)) (op x2 x2))) = (i1 x1 x0)))
    have s4_23 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_16 x0 c900 c900).symm : (i1 c900 x0) = (op x0 (op c900 (op c900 c900)))).trans ((congrArg (fun (h : M) => (op x0 h)) s4_8) : (op x0 (op c900 (op c900 c900))) = (op x0 (op c901 (op c901 c901))))).trans ((s4_16 x0 c901 c901) : (op x0 (op c901 (op c901 c901))) = (i1 c901 x0)))
    have s4_28 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (op c900 (op (i1 c900 c900) c900)) (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op (op c900 (op h c900)) (i1 c900 c900))) (s4_23 c900)) : (op (op c900 (op (i1 c900 c900) c900)) (i1 c900 c900)) = (op (op c900 (op (i1 c901 c900) c900)) (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c900 (op (i1 c901 c900) c900)) h)) (s4_23 c900)) : (op (op c900 (op (i1 c901 c900) c900)) (i1 c900 c900)) = (op (op c900 (op (i1 c901 c900) c900)) (i1 c901 c900)))).trans ((s4_6 c900 c901) : (op (op c900 (op (i1 c901 c900) c900)) (i1 c901 c900)) = c901))
    exact (s4_28 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => j4 (i2 (op x0 (op x0 x0))) x0 (e4 (op x0 (op x0 x0)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 (op x1 x0)) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 (op x1 x0)) x1) (op x2 x2))) = x1)
  have e10 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x0)) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 (op x1 x0)) x1) x0) = x1)
  have e12 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => ((e5 x0) : (i2 (op x0 (op x0 x0))) = x0)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e18 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e16 x0)) : (i2 (d1 x0)) = (i2 (op x0 (op x0 x0)))).trans ((e12 x0) : (i2 (op x0 (op x0 x0))) = x0))
  have e26 : ∀ (x0 x2 : M), (op (op x0 (op (i1 x2 x0) x0)) (i1 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h x0)) (fun (h : M) => ⟨(op (op x0 (op h x0)) h), (e10 x0 h)⟩) (op (op x0 (op (i1 x2 x0) x0)) (i1 x2 x0)) x2 (e10 x0 (i1 x2 x0))
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x1) = (d2 x1 x0) := fun x0 x1 => ((e27 x1 x0).symm : (op (op x0 (op x1 x0)) x1) = (d2 x1 x0))
  have e29 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e27 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op (op x1 (op x0 x1)) x0) x1)).trans ((e10 x1 x0) : (i1 (op (op x1 (op x0 x1)) x0) x1) = x0))
  have e30 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e27 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (op (op x1 (op (i1 x0 x1) x1)) (i1 x0 x1))).trans ((e26 x1 x0) : (op (op x1 (op (i1 x0 x1) x1)) (i1 x0 x1)) = x0))
  have e36 : ∀ (x0 : M), (op (d1 x0) x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e17 x0).symm) : (op (d1 x0) x0) = (op (op x0 (op x0 x0)) x0)).trans ((e28 x0 x0) : (op (op x0 (op x0 x0)) x0) = (d2 x0 x0)))
  have e50 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x1 x0) (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x2)))) (e28 x0 x1).symm) : (op x0 (op (d2 x1 x0) (op x2 x2))) = (op x0 (op (op (op x0 (op x1 x0)) x1) (op x2 x2)))).trans ((e8 x0 x1 x2) : (op x0 (op (op (op x0 (op x1 x0)) x1) (op x2 x2))) = x1))
  have e51 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) x0) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x0) (op x2 x2)), (e50 x0 h x2)⟩) (op (d2 (op x0 x3) x0) (op x2 x2)) x3 (e50 x0 (op x0 x3) x2)
  obtain ⟨d3, e52⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (d2 x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e52 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (op (d2 x1 x0) (op x1 x1)))).trans ((e50 x0 x1 x1) : (op x0 (op (d2 x1 x0) (op x1 x1))) = x1))
  have e55 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e52 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (op (d2 (op x0 x1) x0) (op (op x0 x1) (op x0 x1)))).trans ((e51 x0 (op x0 x1) x1) : (op (d2 (op x0 x1) x0) (op (op x0 x1) (op x0 x1))) = x1))
  have e56 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x0) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e51 x0 x2 x1) : (op (d2 (op x0 x1) x0) (op x2 x2)) = x1)
  have e57 : ∀ (x0 x2 x3 : M), (d2 (op x0 (op x3 (op x2 x2))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x2 x2)))) (fun (h : M) => ⟨(d2 h x0), (e50 x0 h x2)⟩) (d2 (op x0 (op x3 (op x2 x2))) x0) x3 (e50 x0 (op x0 (op x3 (op x2 x2))) x2)
  have e58 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 (op x2 x2))) x0) = x1 := fun x0 x1 x2 => ((e57 x0 x2 x1) : (d2 (op x0 (op x1 (op x2 x2))) x0) = x1)
  have e59 : ∀ (x0 x1 : M), (op x0 (d1 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e17 (d2 x1 x0)).symm) : (op x0 (d1 (d2 x1 x0))) = (op x0 (op (d2 x1 x0) (op (d2 x1 x0) (d2 x1 x0))))).trans ((e50 x0 x1 (d2 x1 x0)) : (op x0 (op (d2 x1 x0) (op (d2 x1 x0) (d2 x1 x0)))) = x1))
  have e67 : ∀ (x0 : M), (d3 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e17 x0).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x0 x0)) x0)).trans ((e55 x0 (op x0 x0)) : (d3 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e69 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) (op x1 (op x0 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x1 (op x0 x1)))) (e28 x1 x0).symm) : (d3 (d2 x0 x1) (op x1 (op x0 x1))) = (d3 (op (op x1 (op x0 x1)) x0) (op x1 (op x0 x1)))).trans ((e55 (op x1 (op x0 x1)) x0) : (d3 (op (op x1 (op x0 x1)) x0) (op x1 (op x0 x1))) = x0))
  have e80 : ∀ (x0 x1 : M), (d1 (d2 (op x0 x1) x0)) = x1 := fun x0 x1 => (((e17 (d2 (op x0 x1) x0)).symm : (d1 (d2 (op x0 x1) x0)) = (op (d2 (op x0 x1) x0) (op (d2 (op x0 x1) x0) (d2 (op x0 x1) x0)))).trans ((e56 x0 x1 (d2 (op x0 x1) x0)) : (op (d2 (op x0 x1) x0) (op (d2 (op x0 x1) x0) (d2 (op x0 x1) x0))) = x1))
  have e112 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 h))) (e30 x1 x0).symm) : (op x0 (d1 x1)) = (op x0 (d1 (d2 (i1 x1 x0) x0)))).trans ((e59 x0 (i1 x1 x0)) : (op x0 (d1 (d2 (i1 x1 x0) x0))) = (i1 x1 x0)))
  have e120 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (i2 x1) := fun x0 x1 => (((e18 (d2 (op x0 x1) x0)).symm : (d2 (op x0 x1) x0) = (i2 (d1 (d2 (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (i2 h)) (e80 x0 x1)) : (i2 (d1 (d2 (op x0 x1) x0))) = (i2 x1)))
  have e132 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x0) := fun x0 x1 => (((e80 x0 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d1 (d2 (op x0 (op x0 (op x1 x1))) x0))).trans ((congrArg (fun (h : M) => (d1 h)) (e58 x0 x0 x1)) : (d1 (d2 (op x0 (op x0 (op x1 x1))) x0)) = (d1 x0)))
  have e149 : ∀ (x0 x1 : M), (d3 (i1 x0 x1) x1) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e112 x1 x0).symm) : (d3 (i1 x0 x1) x1) = (d3 (op x1 (d1 x0)) x1)).trans ((e55 x1 (d1 x0)) : (d3 (op x1 (d1 x0)) x1) = (d1 x0)))
  have e161 : ∀ (x0 : M), (i2 (op x0 x0)) = (d2 (d1 x0) x0) := fun x0 => (((e120 x0 (op x0 x0)).symm : (i2 (op x0 x0)) = (d2 (op x0 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e17 x0)) : (d2 (op x0 (op x0 x0)) x0) = (d2 (d1 x0) x0)))
  have e173 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e67 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e132 x0 x1).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x1 x1)) x0))).trans ((e55 x0 (op x1 x1)) : (d3 (op x0 (op x1 x1)) x0) = (op x1 x1)))
  have e179 : ∀ (x0 x1 : M), (d3 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e173 x1 x0).symm) : (d3 (op x0 x0) x1) = (d3 (op x1 x1) x1)).trans ((e55 x1 x1) : (d3 (op x1 x1) x1) = x1))
  have e182 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (op x1 x1)) := fun x0 x1 => (((e173 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e132 (op x1 x1) x1) : (op (op x1 x1) (op x1 x1)) = (d1 (op x1 x1))))
  have e203 : ∀ (x0 : M), (d1 (op x0 x0)) = (op x0 x0) := fun x0 => (((((e132 (op x0 x0) x0).symm : (d1 (op x0 x0)) = (op (op x0 x0) (op x0 x0))).trans ((e67 (op x0 x0)).symm : (op (op x0 x0) (op x0 x0)) = (d3 (d1 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e182 x0 x0).symm) : (d3 (d1 (op x0 x0)) (op x0 x0)) = (d3 (op x0 x0) (op x0 x0)))).trans ((e179 x0 (op x0 x0)) : (d3 (op x0 x0) (op x0 x0)) = (op x0 x0)))
  have e232 : ∀ (x0 : M), (i2 (op x0 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e203 x0).symm) : (i2 (op x0 x0)) = (i2 (d1 (op x0 x0)))).trans ((e18 (op x0 x0)) : (i2 (d1 (op x0 x0))) = (op x0 x0)))
  have e280 : ∀ (x0 : M), (d2 (d1 x0) x0) = (op x0 x0) := fun x0 => (((e161 x0).symm : (d2 (d1 x0) x0) = (i2 (op x0 x0))).trans ((e232 x0) : (i2 (op x0 x0)) = (op x0 x0)))
  have e420 : ∀ (x0 : M), (op x0 (d2 x0 x0)) = (d1 x0) := fun x0 => (((((e179 x0 (op x0 (d2 x0 x0))).symm : (op x0 (d2 x0 x0)) = (d3 (op x0 x0) (op x0 (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h (op x0 (d2 x0 x0)))) (e280 x0).symm) : (d3 (op x0 x0) (op x0 (d2 x0 x0))) = (d3 (d2 (d1 x0) x0) (op x0 (d2 x0 x0))))).trans ((congrArg (fun (h : M) => (d3 (d2 (d1 x0) x0) (op x0 h))) (e36 x0).symm) : (d3 (d2 (d1 x0) x0) (op x0 (d2 x0 x0))) = (d3 (d2 (d1 x0) x0) (op x0 (op (d1 x0) x0))))).trans ((e69 (d1 x0) x0) : (d3 (d2 (d1 x0) x0) (op x0 (op (d1 x0) x0))) = (d1 x0)))
  have e433 : ∀ (x0 : M), (op x0 x0) = (d2 x0 x0) := fun x0 => ((((e67 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e420 x0).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (d2 x0 x0)) x0))).trans ((e55 x0 (d2 x0 x0)) : (d3 (op x0 (d2 x0 x0)) x0) = (d2 x0 x0)))
  have e439 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x1 x1) := fun x0 x1 => ((((e433 x0).symm : (d2 x0 x0) = (op x0 x0)).trans ((e173 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e433 x1) : (op x1 x1) = (d2 x1 x1)))
  have e440 : ∀ (x0 x1 : M), (i1 (d2 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e439 x1 x0).symm) : (i1 (d2 x0 x0) x1) = (i1 (d2 x1 x1) x1)).trans ((e29 x1 x1) : (i1 (d2 x1 x1) x1) = x1))
  have e448 : ∀ (x0 x1 : M), (d3 (d2 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e433 x0).symm) : (d3 (d2 x0 x0) x1) = (d3 (op x0 x0) x1)).trans ((e179 x0 x1) : (d3 (op x0 x0) x1) = x1))
  have e457 : ∀ (x0 : M), (d1 x0) = x0 := fun x0 => (((((e420 x0).symm : (d1 x0) = (op x0 (d2 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e433 x0).symm) : (op x0 (d2 x0 x0)) = (op x0 (op x0 x0)))).trans ((e448 x0 (op x0 (op x0 x0))).symm : (op x0 (op x0 x0)) = (d3 (d2 x0 x0) (op x0 (op x0 x0))))).trans ((e69 x0 x0) : (d3 (d2 x0 x0) (op x0 (op x0 x0))) = x0))
  have e459 : ∀ (x0 x1 : M), (d2 x0 x0) = (d3 x1 x1) := fun x0 x1 => ((((e457 (d2 x0 x0)).symm : (d2 x0 x0) = (d1 (d2 x0 x0))).trans ((e149 (d2 x0 x0) x1).symm : (d1 (d2 x0 x0)) = (d3 (i1 (d2 x0 x0) x1) x1))).trans ((congrArg (fun (h : M) => (d3 h x1)) (e440 x0 x1)) : (d3 (i1 (d2 x0 x0) x1) x1) = (d3 x1 x1)))
  have e461 : ∀ (x0 x1 : M), (i1 (d3 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e459 x1 x0).symm) : (i1 (d3 x0 x0) x1) = (i1 (d2 x1 x1) x1)).trans ((e29 x1 x1) : (i1 (d2 x1 x1) x1) = x1))
  have e463 : ∀ (x0 x1 : M), (d3 (d3 x0 x0) x1) = x1 := fun x0 x1 => ((((((congrArg (fun (h : M) => (d3 (d3 x0 x0) h)) (e457 x1).symm) : (d3 (d3 x0 x0) x1) = (d3 (d3 x0 x0) (d1 x1))).trans ((congrArg (fun (h : M) => (d3 (d3 x0 x0) h)) (e420 x1).symm) : (d3 (d3 x0 x0) (d1 x1)) = (d3 (d3 x0 x0) (op x1 (d2 x1 x1))))).trans ((congrArg (fun (h : M) => (d3 (d3 x0 x0) (op x1 h))) (e433 x1).symm) : (d3 (d3 x0 x0) (op x1 (d2 x1 x1))) = (d3 (d3 x0 x0) (op x1 (op x1 x1))))).trans ((congrArg (fun (h : M) => (d3 h (op x1 (op x1 x1)))) (e459 x1 x0).symm) : (d3 (d3 x0 x0) (op x1 (op x1 x1))) = (d3 (d2 x1 x1) (op x1 (op x1 x1))))).trans ((e69 x1 x1) : (d3 (d2 x1 x1) (op x1 (op x1 x1))) = x1))
  have e473 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e457 x1).symm) : (op x0 x1) = (op x0 (d1 x1))).trans ((e112 x0 x1) : (op x0 (d1 x1)) = (i1 x1 x0)))
  have e474 : ∀ (x0 x1 : M), (i1 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e473 x1 (d3 x0 x1)).symm : (i1 (d3 x0 x1) x1) = (op x1 (d3 x0 x1))).trans ((e54 x1 x0) : (op x1 (d3 x0 x1)) = x0))
  have e476 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e474 x0 x1).symm) : (d2 x0 x1) = (d2 (i1 (d3 x0 x1) x1) x1)).trans ((e30 (d3 x0 x1) x1) : (d2 (i1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e480 : ∀ (x0 x1 : M), (i1 x0 (i1 (i1 x1 x0) x1)) = (d3 x0 x1) := fun x0 x1 => ((((((e473 (i1 (i1 x1 x0) x1) x0).symm : (i1 x0 (i1 (i1 x1 x0) x1)) = (op (i1 (i1 x1 x0) x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e473 x1 (i1 x1 x0)).symm) : (op (i1 (i1 x1 x0) x1) x0) = (op (op x1 (i1 x1 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x1 h) x0)) (e473 x0 x1).symm) : (op (op x1 (i1 x1 x0)) x0) = (op (op x1 (op x0 x1)) x0))).trans ((e28 x1 x0) : (op (op x1 (op x0 x1)) x0) = (d2 x0 x1))).trans ((e476 x0 x1) : (d2 x0 x1) = (d3 x0 x1)))
  have e482 : ∀ (x0 x1 : M), (i1 (i1 x0 (d3 x1 x1)) x0) = x0 := fun x0 x1 => ((((e461 x1 (i1 (i1 x0 (d3 x1 x1)) x0)).symm : (i1 (i1 x0 (d3 x1 x1)) x0) = (i1 (d3 x1 x1) (i1 (i1 x0 (d3 x1 x1)) x0))).trans ((e480 (d3 x1 x1) x0) : (i1 (d3 x1 x1) (i1 (i1 x0 (d3 x1 x1)) x0)) = (d3 (d3 x1 x1) x0))).trans ((e463 x1 x0) : (d3 (d3 x1 x1) x0) = x0))
  have e486 : ∀ (x0 x1 : M), (d3 x0 x0) = (i1 x0 (d3 x1 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x0)) (e482 x0 x1).symm) : (d3 x0 x0) = (d3 (i1 (i1 x0 (d3 x1 x1)) x0) x0)).trans ((e149 (i1 x0 (d3 x1 x1)) x0) : (d3 (i1 (i1 x0 (d3 x1 x1)) x0) x0) = (d1 (i1 x0 (d3 x1 x1))))).trans ((e457 (i1 x0 (d3 x1 x1))) : (d1 (i1 x0 (d3 x1 x1))) = (i1 x0 (d3 x1 x1))))
  have e489 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => (((((e463 x1 (d3 x0 x0)).symm : (d3 x0 x0) = (d3 (d3 x1 x1) (d3 x0 x0))).trans ((congrArg (fun (h : M) => (d3 h (d3 x0 x0))) (e486 x1 x0)) : (d3 (d3 x1 x1) (d3 x0 x0)) = (d3 (i1 x1 (d3 x0 x0)) (d3 x0 x0)))).trans ((e149 x1 (d3 x0 x0)) : (d3 (i1 x1 (d3 x0 x0)) (d3 x0 x0)) = (d1 x1))).trans ((e457 x1) : (d1 x1) = x1))
  intro ua ub
  exact (e489 ua ua).symm.trans (e489 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 (op x0 x1)) x0) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

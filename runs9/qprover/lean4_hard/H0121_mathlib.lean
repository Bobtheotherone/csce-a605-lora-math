import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) (op x1 x0)) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) (op x1 x0)) x1) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) (op x0 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) (op x0 x2)) x0) x0) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 (op c900 c910)) (op c910 c900)) c910) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 (op c900 c910)) h) c910) c910) c910)) s2_4) : (op (op (op (op (op c910 (op c900 c910)) (op c910 c900)) c910) c910) c910) = (op (op (op (op (op c910 (op c900 c910)) (op c910 c901)) c910) c910) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 (op c900 c910)) (op c910 c901)) c910) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) (op x0 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) (op x0 x2)) x0) x0) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) (op x0 x2)) x0) x0) x0)) (s4_5 x0 x0 x1).symm) : (op (op (op (op (op x0 x1) (op x0 x2)) x0) x0) x0) = (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) (op x0 x1)) x0) x0) x0)) (op x0 x2)) x0) x0) x0)).trans ((s4_5 x0 (op (op (op (op x0 (op x0 x0)) (op x0 x1)) x0) x0) x2) : (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) (op x0 x1)) x0) x0) x0)) (op x0 x2)) x0) x0) x0) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h (op x1 x2)) x1) x1) x1)) (s4_6 x1 x0).symm) : (op (op (op (op x0 (op x1 x2)) x1) x1) x1) = (op (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) x1) x1)).trans ((s4_16 x1 (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) x1) x1) = x2))
    have s4_25 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (s4_17 x0 (op x1 x2) x0).symm) : (op (op (op x0 x1) x1) x1) = (op (op (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) (op x1 x2)) x1) x1) x1)).trans ((s4_17 (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1 x2) : (op (op (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) (op x1 x2)) x1) x1) x1) = x2))
    exact (((s4_25 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s4_25 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x0)) x1) x0 (e4 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) (op x0 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) (op x0 x2)) x0) x0) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0)
  have e19 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 (op x1 x0)) (op x0 (op x3 x0))) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op x1 x0)) (op x0 h)) x0) x0), (e6 x0 x1 h)⟩) (op (op (op (op x0 (op x1 x0)) (op x0 (op x3 x0))) x0) x0) x3 (e6 x0 x1 (op x3 x0))
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op x0 x1)) (op x1 x0)) x1) x1) := ⟨fun x0 x1 => (op (op (op (op x1 (op x0 x1)) (op x1 x0)) x1) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e20 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op x0 x1)) (op x1 x0)) x1) x1) x1)).trans ((e6 x1 x0 x0) : (op (op (op (op (op x1 (op x0 x1)) (op x1 x0)) x1) x1) x1) = x0))
  have e23 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e20 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op (op x0 x1) x1)) (op x1 (op x0 x1))) x1) x1)).trans ((e19 x1 (op x0 x1) x0) : (op (op (op (op x1 (op (op x0 x1) x1)) (op x1 (op x0 x1))) x1) x1) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) (op x0 (op x2 x0))) x0) x0) = x2 := fun x0 x1 x2 => ((e19 x0 x1 x2) : (op (op (op (op x0 (op x1 x0)) (op x0 (op x2 x0))) x0) x0) = x2)
  have e25 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x1 x0)) (op x0 (op (op x3 x0) x0))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 (op x1 x0)) (op x0 h)) x0), (e6 x0 x1 h)⟩) (op (op (op x0 (op x1 x0)) (op x0 (op (op x3 x0) x0))) x0) x3 (e6 x0 x1 (op (op x3 x0) x0))
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 (op x0 x1)) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x1)) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e26 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op x1 (op x0 x1)) (op x1 x0)) x1) x1) x1)).trans ((e6 x1 x0 x0) : (op (op (op (op (op x1 (op x0 x1)) (op x1 x0)) x1) x1) x1) = x0))
  have e29 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e26 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op (op x0 x1) x1) x1)) (op x1 (op (op x0 x1) x1))) x1)).trans ((e25 x1 (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op (op x0 x1) x1) x1)) (op x1 (op (op x0 x1) x1))) x1) = x0))
  have e31 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x0)) (op x0 (op (op (op x3 x0) x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op h x0) x0) x0)) (fun (h : M) => ⟨(op (op x0 (op x1 x0)) (op x0 h)), (e6 x0 x1 h)⟩) (op (op x0 (op x1 x0)) (op x0 (op (op (op x3 x0) x0) x0))) x3 (e6 x0 x1 (op (op (op x3 x0) x0) x0))
  obtain ⟨d3, e32⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x0 x1)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e35 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x1) x1) x1) = x0 := fun x0 x1 => (((e32 (op (op (op x0 x1) x1) x1) x1) : (d3 (op (op (op x0 x1) x1) x1) x1) = (op (op x1 (op (op (op (op x0 x1) x1) x1) x1)) (op x1 (op (op (op x0 x1) x1) x1)))).trans ((e31 x1 (op (op (op x0 x1) x1) x1) x0) : (op (op x1 (op (op (op (op x0 x1) x1) x1) x1)) (op x1 (op (op (op x0 x1) x1) x1))) = x0))
  have e50 : ∀ (x0 x1 : M), (i2 (op x0 x1) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) (d1 x1 x0))) (e22 x1 x0).symm) : (i2 (op x0 x1) (d1 x1 x0)) = (i2 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0))).trans ((e10 x0 (d1 x1 x0)) : (i2 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0)) = x0))
  obtain ⟨d4, e83⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e84 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x1) = (d4 x0 x1) := fun x0 x1 => ((e83 x0 x1).symm : (op (op (op x0 x1) x1) x1) = (d4 x0 x1))
  have e85 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e83 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op (op x0 x1) x1) x1) x1)).trans ((e35 x0 x1) : (d3 (op (op (op x0 x1) x1) x1) x1) = x0))
  have e94 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e28 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (op (d2 x0 x1) x1) x1) x1) x1)).trans ((e35 (d2 x0 x1) x1) : (d3 (op (op (op (d2 x0 x1) x1) x1) x1) x1) = (d2 x0 x1)))
  have e114 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d4 (d1 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e22 x0 x1).symm) : (op (op x0 x1) x1) = (op (op (op (d1 x0 x1) x1) x1) x1)).trans ((e84 (d1 x0 x1) x1) : (op (op (op (d1 x0 x1) x1) x1) x1) = (d4 (d1 x0 x1) x1)))
  have e118 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e84 x0 x1).symm) : (d2 (d4 x0 x1) x1) = (d2 (op (op (op x0 x1) x1) x1) x1)).trans ((e29 (op x0 x1) x1) : (d2 (op (op (op x0 x1) x1) x1) x1) = (op x0 x1)))
  have e122 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = (d4 (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e84 x0 x1).symm) : (op (d4 x0 x1) x1) = (op (op (op (op x0 x1) x1) x1) x1)).trans ((e84 (op x0 x1) x1) : (op (op (op (op x0 x1) x1) x1) x1) = (d4 (op x0 x1) x1)))
  have e174 : ∀ (x0 x1 : M), (i2 x0 (d1 (i1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d1 (i1 x0 x1) x1))) (e7 x1 x0).symm) : (i2 x0 (d1 (i1 x0 x1) x1)) = (i2 (op x1 (i1 x0 x1)) (d1 (i1 x0 x1) x1))).trans ((e50 x1 (i1 x0 x1)) : (i2 (op x1 (i1 x0 x1)) (d1 (i1 x0 x1) x1)) = x1))
  have e321 : ∀ (x0 x1 x2 : M), (d4 (d1 (op (op x0 (op x1 x0)) (op x0 (op x2 x0))) x0) x0) = x2 := fun x0 x1 x2 => (((e114 (op (op x0 (op x1 x0)) (op x0 (op x2 x0))) x0).symm : (d4 (d1 (op (op x0 (op x1 x0)) (op x0 (op x2 x0))) x0) x0) = (op (op (op (op x0 (op x1 x0)) (op x0 (op x2 x0))) x0) x0)).trans ((e24 x0 x1 x2) : (op (op (op (op x0 (op x1 x0)) (op x0 (op x2 x0))) x0) x0) = x2))
  have e322 : ∀ (x0 x1 x3 : M), (d1 (op (op x0 (op x1 x0)) (op x0 (op (d4 x3 x0) x0))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d4 h x0)) (fun (h : M) => ⟨(d1 (op (op x0 (op x1 x0)) (op x0 (op h x0))) x0), (e321 x0 x1 h)⟩) (d1 (op (op x0 (op x1 x0)) (op x0 (op (d4 x3 x0) x0))) x0) x3 (e321 x0 x1 (d4 x3 x0))
  obtain ⟨d5, e323⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) x1) := ⟨fun x0 x1 => (d1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) x1), fun x0 x1 => rfl⟩
  have e325 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e323 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (d1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) x1) x1)).trans ((e321 x1 x0 x0) : (d4 (d1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) x1) x1) = x0))
  have e326 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e323 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (d1 (op (op x1 (op (d4 x0 x1) x1)) (op x1 (op (d4 x0 x1) x1))) x1)).trans ((e322 x1 (d4 x0 x1) x0) : (d1 (op (op x1 (op (d4 x0 x1) x1)) (op x1 (op (d4 x0 x1) x1))) x1) = x0))
  obtain ⟨d6, e329⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e330 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op x0 (op x1 x0))) = (d6 x1 x0) := fun x0 x1 => ((e329 x1 x0).symm : (op (op x0 (op x1 x0)) (op x0 (op x1 x0))) = (d6 x1 x0))
  have e331 : ∀ (x0 x1 : M), (d4 (d1 (d6 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (d1 h x1) x1)) (e329 x0 x1)) : (d4 (d1 (d6 x0 x1) x1) x1) = (d4 (d1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) x1) x1)).trans ((e321 x1 x0 x0) : (d4 (d1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1))) x1) x1) = x0))
  have e334 : ∀ (x0 x1 x3 : M), (op x0 (op (d4 (d1 (op (op x0 (op x1 x0)) x3) x0) x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d4 (d1 (op (op x0 (op x1 x0)) h) x0) x0)) (fun (h : M) => ⟨(op x0 (op h x0)), (e321 x0 x1 h)⟩) (op x0 (op (d4 (d1 (op (op x0 (op x1 x0)) x3) x0) x0) x0)) x3 (e321 x0 x1 (d4 (d1 (op (op x0 (op x1 x0)) x3) x0) x0))
  have e335 : ∀ (x0 x1 x2 : M), (op x0 (d4 (op (op x0 (op x1 x0)) x2) x0)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (d4 h x0))) (e22 (op (op x0 (op x1 x0)) x2) x0).symm) : (op x0 (d4 (op (op x0 (op x1 x0)) x2) x0)) = (op x0 (d4 (op (d1 (op (op x0 (op x1 x0)) x2) x0) x0) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e122 (d1 (op (op x0 (op x1 x0)) x2) x0) x0).symm) : (op x0 (d4 (op (d1 (op (op x0 (op x1 x0)) x2) x0) x0) x0)) = (op x0 (op (d4 (d1 (op (op x0 (op x1 x0)) x2) x0) x0) x0)))).trans ((e334 x0 x1 x2) : (op x0 (op (d4 (d1 (op (op x0 (op x1 x0)) x2) x0) x0) x0)) = x2))
  have e363 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e325 x0 x1).symm) : (d3 x0 x1) = (d3 (d4 (d5 x0 x1) x1) x1)).trans ((e85 (d5 x0 x1) x1) : (d3 (d4 (d5 x0 x1) x1) x1) = (d5 x0 x1)))
  have e377 : ∀ (x0 x1 : M), (d2 x0 x1) = (d6 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e331 x0 x1).symm) : (d2 x0 x1) = (d2 (d4 (d1 (d6 x0 x1) x1) x1) x1)).trans ((e118 (d1 (d6 x0 x1) x1) x1) : (d2 (d4 (d1 (d6 x0 x1) x1) x1) x1) = (op (d1 (d6 x0 x1) x1) x1))).trans ((e22 (d6 x0 x1) x1) : (op (d1 (d6 x0 x1) x1) x1) = (d6 x0 x1)))
  have e417 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d6 x0 x1) := fun x0 x1 => ((((e363 (op x0 x1) x1).symm : (d5 (op x0 x1) x1) = (d3 (op x0 x1) x1)).trans ((e94 x0 x1) : (d3 (op x0 x1) x1) = (d2 x0 x1))).trans ((e377 x0 x1) : (d2 x0 x1) = (d6 x0 x1)))
  have e421 : ∀ (x0 x1 : M), (d6 (d1 x0 x1) x1) = (d5 x0 x1) := fun x0 x1 => (((e417 (d1 x0 x1) x1).symm : (d6 (d1 x0 x1) x1) = (d5 (op (d1 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e22 x0 x1)) : (d5 (op (d1 x0 x1) x1) x1) = (d5 x0 x1)))
  have e441 : ∀ (x0 x1 : M), (op x0 x0) = (d6 x1 (i2 x0 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e9 x0 x1).symm) : (op x0 x0) = (op x0 (op (i2 x0 x1) (op x1 (i2 x0 x1))))).trans ((congrArg (fun (h : M) => (op h (op (i2 x0 x1) (op x1 (i2 x0 x1))))) (e9 x0 x1).symm) : (op x0 (op (i2 x0 x1) (op x1 (i2 x0 x1)))) = (op (op (i2 x0 x1) (op x1 (i2 x0 x1))) (op (i2 x0 x1) (op x1 (i2 x0 x1)))))).trans ((e330 (i2 x0 x1) x1) : (op (op (i2 x0 x1) (op x1 (i2 x0 x1))) (op (i2 x0 x1) (op x1 (i2 x0 x1)))) = (d6 x1 (i2 x0 x1))))
  obtain ⟨d7, e489⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op (op x1 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e490 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x1) = (d7 x1 x0) := fun x0 x1 => ((e489 x1 x0).symm : (op (op x0 (op x1 x0)) x1) = (d7 x1 x0))
  have e491 : ∀ (x0 x1 : M), (op x0 (d4 (d7 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d4 h x0))) (e489 x1 x0)) : (op x0 (d4 (d7 x1 x0) x0)) = (op x0 (d4 (op (op x0 (op x1 x0)) x1) x0))).trans ((e335 x0 x1 x1) : (op x0 (d4 (op (op x0 (op x1 x0)) x1) x0)) = x1))
  have e524 : ∀ (x0 x1 : M), (d4 (d7 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e8 x1 (d4 (d7 x0 x1) x1)).symm : (d4 (d7 x0 x1) x1) = (i1 (op x1 (d4 (d7 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e491 x1 x0)) : (i1 (op x1 (d4 (d7 x0 x1) x1)) x1) = (i1 x0 x1)))
  have e549 : ∀ (x0 x1 : M), (d7 x0 (i2 x1 x0)) = (op x1 x0) := fun x0 x1 => (((e490 (i2 x1 x0) x0).symm : (d7 x0 (i2 x1 x0)) = (op (op (i2 x1 x0) (op x0 (i2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e9 x1 x0)) : (op (op (i2 x1 x0) (op x0 (i2 x1 x0))) x0) = (op x1 x0)))
  have e705 : ∀ (x0 x1 : M), (op x0 x0) = (d5 (i1 x0 x1) x1) := fun x0 x1 => ((((e441 x0 (d1 (i1 x0 x1) x1)) : (op x0 x0) = (d6 (d1 (i1 x0 x1) x1) (i2 x0 (d1 (i1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d6 (d1 (i1 x0 x1) x1) h)) (e174 x0 x1)) : (d6 (d1 (i1 x0 x1) x1) (i2 x0 (d1 (i1 x0 x1) x1))) = (d6 (d1 (i1 x0 x1) x1) x1))).trans ((e421 (i1 x0 x1) x1) : (d6 (d1 (i1 x0 x1) x1) x1) = (d5 (i1 x0 x1) x1)))
  have e736 : ∀ (x0 x1 : M), (d5 (i1 x0 x1) x1) = (d7 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e524 x0 x1).symm) : (d5 (i1 x0 x1) x1) = (d5 (d4 (d7 x0 x1) x1) x1)).trans ((e326 (d7 x0 x1) x1) : (d5 (d4 (d7 x0 x1) x1) x1) = (d7 x0 x1)))
  have e829 : ∀ (x0 x1 : M), (op x0 x0) = (d7 x0 x1) := fun x0 x1 => (((e705 x0 x1) : (op x0 x0) = (d5 (i1 x0 x1) x1)).trans ((e736 x0 x1) : (d5 (i1 x0 x1) x1) = (d7 x0 x1)))
  have e832 : ∀ (x0 x1 : M), (d1 (d7 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e829 x0 x1).symm) : (d1 (d7 x0 x1) x0) = (d1 (op x0 x0) x0)).trans ((e23 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e858 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e23 x0 x1).symm : x0 = (d1 (op x0 x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e549 x1 x0).symm) : (d1 (op x0 x1) x1) = (d1 (d7 x1 (i2 x0 x1)) x1))).trans ((e832 x1 (i2 x0 x1)) : (d1 (d7 x1 (i2 x0 x1)) x1) = x1))
  intro ua ub
  exact (e858 ua ua).symm.trans (e858 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) (op x1 x0)) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

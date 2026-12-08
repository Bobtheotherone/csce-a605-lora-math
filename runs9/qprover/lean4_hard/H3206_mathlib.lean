import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 (op x0 x2))) (op x0 x2))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 (op x0 x2))) (op x0 x2))) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c900 (op c900 c910))) (op c900 c910)) = (op (op c901 (op c901 (op c901 c910))) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x1 (op x1 x2))) (op x1 x2))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x1 (op x1 x2))) (op x1 x2))) x0) x0) = x1)
    have s2_4 : (op (op c900 (op c900 (op c900 c910))) (op c900 c910)) = (op (op c901 (op c901 (op c901 c910))) (op c901 c910)) := (hyp : (op (op c900 (op c900 (op c900 c910))) (op c900 c910)) = (op (op c901 (op c901 (op c901 c910))) (op c901 c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op (op c900 (op (op c900 (op c900 (op c900 c910))) (op c900 c910))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 (op c900 (op c900 c910))) (op c900 c910))) c900) c900) = (op (op (op c900 (op (op c901 (op c901 (op c901 c910))) (op c901 c910))) c900) c900))).trans ((s2_3 c900 c901 c910) : (op (op (op c900 (op (op c901 (op c901 (op c901 c910))) (op c901 c910))) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (i1 x2 x1) (op (i1 x2 x1) x1))) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x0 (op x0 x1))) (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x0 (op x0 x1))) (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) x1) x0 (e2 x1 (op (op x0 (op x0 (op x0 x1))) (op x0 x1)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x1 (op x1 x2))) (op x1 x2))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x1 (op x1 x2))) (op x1 x2))) x0) x0) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op (i1 x2 x1) (op (i1 x2 x1) x1))) (op (i1 x2 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h (op h (op h x1))) (op h x1)), (e6 h x1)⟩) (op (op (i1 x2 x1) (op (i1 x2 x1) (op (i1 x2 x1) x1))) (op (i1 x2 x1) x1)) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 (op x0 x1))) (op x0 x1)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) x1)).trans ((e6 x0 x1) : (i1 (op (op x0 (op x0 (op x0 x1))) (op x0 x1)) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (op (i1 x0 x1) (op (i1 x0 x1) x1))) (op (i1 x0 x1) x1))).trans ((e7 x1 x0) : (op (op (i1 x0 x1) (op (i1 x0 x1) (op (i1 x0 x1) x1))) (op (i1 x0 x1) x1)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x2).symm) : (op (op (op x0 (d1 x1 x2)) x0) x0) = (op (op (op x0 (op (op x1 (op x1 (op x1 x2))) (op x1 x2))) x0) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op x1 (op x1 (op x1 x2))) (op x1 x2))) x0) x0) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op x3 x0) x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x2)) x0), (e15 x0 h x2)⟩) (op (op x0 (d1 (op x3 x0) x2)) x0) x3 (e15 x0 (op x3 x0) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x0)) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op x0 (d1 x1 x1)) x0) = (d2 x1 x0) := fun x0 x1 => ((e17 x1 x0).symm : (op (op x0 (d1 x1 x1)) x0) = (d2 x1 x0))
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x0)) x1) x1)).trans ((e15 x1 x0 x0) : (op (op (op x1 (d1 x0 x0)) x1) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) (op x0 x1))) x1)).trans ((e16 x1 (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) (op x0 x1))) x1) = x0))
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 (op x1 x0) x2)) x0) = x1 := fun x0 x1 x2 => ((e16 x0 x2 x1) : (op (op x0 (d1 (op x1 x0) x2)) x0) = x1)
  have e22 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x3 x0) x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x2)), (e15 x0 h x2)⟩) (op x0 (d1 (op (op x3 x0) x0) x2)) x3 (e15 x0 (op (op x3 x0) x0) x2)
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x1 x0) x0) x2)) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (op x0 (d1 (op (op x1 x0) x0) x2)) = x1)
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op (op (op x0 x3) x0) x0) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x2), (e15 x0 h x2)⟩) (d1 (op (op (op x0 x3) x0) x0) x2) x3 (e15 x0 (op (op (op x0 x3) x0) x0) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x0) x0) x2) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op (op (op x0 x1) x0) x0) x2) = x1)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (op (op x2 x0) x2) x2) := fun x0 x1 x2 => (((e15 x2 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (op (op x2 (d1 (i1 x0 x1) x1)) x2) x2)).trans ((congrArg (fun (h : M) => (op (op (op x2 h) x2) x2)) (e11 x0 x1)) : (op (op (op x2 (d1 (i1 x0 x1) x1)) x2) x2) = (op (op (op x2 x0) x2) x2)))
  have e39 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1)) = (d2 (d2 x1 x0) x0) := fun x0 x1 => (((e20 (op x0 (d1 x1 x1)) x0).symm : (op x0 (d1 x1 x1)) = (d2 (op (op x0 (d1 x1 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e18 x0 x1)) : (d2 (op (op x0 (d1 x1 x1)) x0) x0) = (d2 (d2 x1 x0) x0)))
  have e46 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e20 (op x0 (d1 (op x1 x0) x2)) x0).symm : (op x0 (d1 (op x1 x0) x2)) = (d2 (op (op x0 (d1 (op x1 x0) x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e21 x0 x1 x2)) : (d2 (op (op x0 (d1 (op x1 x0) x2)) x0) x0) = (d2 x1 x0)))
  have e53 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op (op x0 x1) x1) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op (op x0 x1) x1) x2))) (e23 x1 x0 x2).symm) : (d2 x0 (d1 (op (op x0 x1) x1) x2)) = (d2 (op x1 (d1 (op (op x0 x1) x1) x2)) (d1 (op (op x0 x1) x1) x2))).trans ((e20 x1 (d1 (op (op x0 x1) x1) x2)) : (d2 (op x1 (d1 (op (op x0 x1) x1) x2)) (d1 (op (op x0 x1) x1) x2)) = x1))
  have e60 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x0 x2).symm) : (d1 x0 x1) = (d1 (op (op (op x0 (d1 x0 x2)) x0) x0) x1)).trans ((e25 x0 (d1 x0 x2) x1) : (d1 (op (op (op x0 (d1 x0 x2)) x0) x0) x1) = (d1 x0 x2)))
  have e64 : ∀ (x0 x1 : M), (d1 x0 x0) = (d1 x0 x1) := fun x0 x1 => ((((e25 x0 (d1 x0 x0) x1).symm : (d1 x0 x0) = (d1 (op (op (op x0 (d1 x0 x0)) x0) x0) x1)).trans ((congrArg (fun (h : M) => (d1 (op h x0) x1)) (e18 x0 x0)) : (d1 (op (op (op x0 (d1 x0 x0)) x0) x0) x1) = (d1 (op (d2 x0 x0) x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e19 x0 x0)) : (d1 (op (d2 x0 x0) x0) x1) = (d1 x0 x1)))
  have e70 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2)) (e60 x0 x2 x1).symm) : (i1 (d1 x0 x1) x2) = (i1 (d1 x0 x2) x2)).trans ((e10 x0 x2) : (i1 (d1 x0 x2) x2) = x0))
  have e71 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e60 (i1 x0 x1) x1 x2).symm : (d1 (i1 x0 x1) x2) = (d1 (i1 x0 x1) x1)).trans ((e11 x0 x1) : (d1 (i1 x0 x1) x1) = x0))
  have e106 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) (d1 (op x0 x1) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x2))) (e46 x1 x0 x2).symm) : (d2 (d2 x0 x1) (d1 (op x0 x1) x2)) = (d2 (op x1 (d1 (op x0 x1) x2)) (d1 (op x0 x1) x2))).trans ((e20 x1 (d1 (op x0 x1) x2)) : (d2 (op x1 (d1 (op x0 x1) x2)) (d1 (op x0 x1) x2)) = x1))
  have e120 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 (d2 x0 x3)) (d2 x0 x3)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (op x0 h) h) x2), (e53 x0 h x2)⟩) (d1 (op (op x0 (d2 x0 x3)) (d2 x0 x3)) x2) x3 (e53 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e121⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d1 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e122 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) x1) x1) = (d3 x1 x0) := fun x0 x1 => ((e121 x1 x0).symm : (d1 (op (op x0 x1) x1) x1) = (d3 x1 x0))
  have e123 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e121 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op (op x0 x1) x1) x1))).trans ((e53 x0 x1 x1) : (d2 x0 (d1 (op (op x0 x1) x1) x1)) = x1))
  have e124 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e121 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1))).trans ((e120 x0 (d2 x0 x1) x1) : (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e135 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e123 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e19 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e138 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e20 x0 x1).symm) : (d3 x0 (op x0 x1)) = (d3 (d2 (op x0 x1) x1) (op x0 x1))).trans ((e124 (op x0 x1) x1) : (d3 (d2 (op x0 x1) x1) (op x0 x1)) = x1))
  have e142 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x1) x1)) (e19 x0 x1).symm) : (d1 (op x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((e122 (d2 x0 x1) x1) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d3 x1 (d2 x0 x1))))
  have e143 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (i1 (d3 x1 x0) x2) := fun x0 x1 x2 => (((e70 (op (op x0 x1) x1) x1 x2).symm : (op (op x0 x1) x1) = (i1 (d1 (op (op x0 x1) x1) x1) x2)).trans ((congrArg (fun (h : M) => (i1 h x2)) (e122 x0 x1)) : (i1 (d1 (op (op x0 x1) x1) x1) x2) = (i1 (d3 x1 x0) x2)))
  have e154 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (d1 x0 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e135 x0 x1).symm) : (op (op x0 (op x0 x1)) x1) = (op (op x0 (op x0 x1)) (op x0 (d3 x0 x1)))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 h)) (op x0 (d3 x0 x1)))) (e135 x0 x1).symm) : (op (op x0 (op x0 x1)) (op x0 (d3 x0 x1))) = (op (op x0 (op x0 (op x0 (d3 x0 x1)))) (op x0 (d3 x0 x1))))).trans ((e9 x0 (d3 x0 x1)) : (op (op x0 (op x0 (op x0 (d3 x0 x1)))) (op x0 (d3 x0 x1))) = (d1 x0 (d3 x0 x1)))).trans ((e64 x0 (d3 x0 x1)).symm : (d1 x0 (d3 x0 x1)) = (d1 x0 x0)))
  have e163 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = (d3 x1 (d2 x0 x1)) := fun x0 x1 x2 => (((e138 x1 (d1 (op x0 x1) x2)).symm : (d1 (op x0 x1) x2) = (d3 x1 (op x1 (d1 (op x0 x1) x2)))).trans ((congrArg (fun (h : M) => (d3 x1 h)) (e46 x1 x0 x2)) : (d3 x1 (op x1 (d1 (op x0 x1) x2))) = (d3 x1 (d2 x0 x1))))
  have e310 : ∀ (x0 x1 : M), (d3 x0 (d2 (d2 x1 x0) x0)) = (d1 x1 x0) := fun x0 x1 => (((e142 (d2 x1 x0) x0).symm : (d3 x0 (d2 (d2 x1 x0) x0)) = (d1 (op (d2 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e19 x1 x0)) : (d1 (op (d2 x1 x0) x0) x0) = (d1 x1 x0)))
  have e334 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (i1 (d3 x0 x0) x2) x0) := fun x0 x1 x2 => (((e26 x0 x1 x0) : (i1 x0 x1) = (op (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e143 x0 x0 x2)) : (op (op (op x0 x0) x0) x0) = (op (i1 (d3 x0 x0) x2) x0)))
  have e357 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 (d1 x0 x0) x1) := fun x0 x1 => (((e20 (op x0 (op x0 x1)) x1).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e154 x0 x1)) : (d2 (op (op x0 (op x0 x1)) x1) x1) = (d2 (d1 x0 x0) x1)))
  have e545 : ∀ (x0 x1 x2 : M), (d1 (op (i1 (d3 x0 x0) x1) x0) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e334 x0 x0 x1).symm) : (d1 (op (i1 (d3 x0 x0) x1) x0) x2) = (d1 (i1 x0 x0) x2)).trans ((e71 x0 x0 x2) : (d1 (i1 x0 x0) x2) = x0))
  have e597 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x0) x1) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e357 x0 x1).symm) : (d2 (d2 (d1 x0 x0) x1) (op x0 x1)) = (d2 (op x0 (op x0 x1)) (op x0 x1))).trans ((e20 x0 (op x0 x1)) : (d2 (op x0 (op x0 x1)) (op x0 x1)) = x0))
  have e605 : ∀ (x0 x1 : M), (d2 (d1 x0 x0) (d3 x0 x1)) = (op x0 x1) := fun x0 x1 => (((e357 x0 (d3 x0 x1)).symm : (d2 (d1 x0 x0) (d3 x0 x1)) = (op x0 (op x0 (d3 x0 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e135 x0 x1)) : (op x0 (op x0 (d3 x0 x1))) = (op x0 x1)))
  have e879 : ∀ (x1 x2 x3 : M), (op (i1 (d3 (d1 x3 x2) (d1 x3 x2)) x1) (d1 x3 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op (i1 (d3 h h) x1) h), (e545 h x1 x2)⟩) (op (i1 (d3 (d1 x3 x2) (d1 x3 x2)) x1) (d1 x3 x2)) x3 (e545 (d1 x3 x2) x1 x2)
  obtain ⟨d4, e880⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (i1 (d3 x0 x0) x0) x0) := ⟨fun x0 => (op (i1 (d3 x0 x0) x0) x0), fun x0 => rfl⟩
  have e881 : ∀ (x0 : M), (op (i1 (d3 x0 x0) x0) x0) = (d4 x0) := fun x0 => ((e880 x0).symm : (op (i1 (d3 x0 x0) x0) x0) = (d4 x0))
  have e882 : ∀ (x0 x1 : M), (d1 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e880 x0)) : (d1 (d4 x0) x1) = (d1 (op (i1 (d3 x0 x0) x0) x0) x1)).trans ((e545 x0 x0 x1) : (d1 (op (i1 (d3 x0 x0) x0) x0) x1) = x0))
  have e883 : ∀ (x0 x1 : M), (d4 (d1 x0 x1)) = x0 := fun x0 x1 => (((e880 (d1 x0 x1)) : (d4 (d1 x0 x1)) = (op (i1 (d3 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1))).trans ((e879 (d1 x0 x1) x1 x0) : (op (i1 (d3 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) = x0))
  have e893 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e882 x0 x0).symm) : (i1 x0 x1) = (i1 (d1 (d4 x0) x0) x1)).trans ((e70 (d4 x0) x0 x1) : (i1 (d1 (d4 x0) x0) x1) = (d4 x0)))
  have e902 : ∀ (x0 x1 : M), (d4 (d3 x0 (d2 x1 x0))) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h)) (e142 x1 x0).symm) : (d4 (d3 x0 (d2 x1 x0))) = (d4 (d1 (op x1 x0) x0))).trans ((e883 (op x1 x0) x0) : (d4 (d1 (op x1 x0) x0)) = (op x1 x0)))
  have e923 : ∀ (x0 : M), (op (d4 (d3 x0 x0)) x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e893 (d3 x0 x0) x0).symm) : (op (d4 (d3 x0 x0)) x0) = (op (i1 (d3 x0 x0) x0) x0)).trans ((e881 x0) : (op (i1 (d3 x0 x0) x0) x0) = (d4 x0)))
  have e924 : ∀ (x0 : M), (d2 (d4 x0) x0) = (d4 (d3 x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e923 x0).symm) : (d2 (d4 x0) x0) = (d2 (op (d4 (d3 x0 x0)) x0) x0)).trans ((e20 (d4 (d3 x0 x0)) x0) : (d2 (op (d4 (d3 x0 x0)) x0) x0) = (d4 (d3 x0 x0))))
  have e1141 : ∀ (x0 : M), (d2 (d2 x0 x0) x0) = x0 := fun x0 => ((((e39 x0 x0).symm : (d2 (d2 x0 x0) x0) = (op x0 (d1 x0 x0))).trans ((e605 x0 (d1 x0 x0)).symm : (op x0 (d1 x0 x0)) = (d2 (d1 x0 x0) (d3 x0 (d1 x0 x0))))).trans ((e123 (d1 x0 x0) x0) : (d2 (d1 x0 x0) (d3 x0 (d1 x0 x0))) = x0))
  have e1174 : ∀ (x0 : M), (d4 (d3 x0 x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d4 (d3 x0 h))) (e1141 x0).symm) : (d4 (d3 x0 x0)) = (d4 (d3 x0 (d2 (d2 x0 x0) x0)))).trans ((e902 x0 (d2 x0 x0)) : (d4 (d3 x0 (d2 (d2 x0 x0) x0))) = (op (d2 x0 x0) x0))).trans ((e19 x0 x0) : (op (d2 x0 x0) x0) = x0))
  have e1177 : ∀ (x0 : M), (d3 x0 x0) = x0 := fun x0 => (((((e1174 (d3 x0 x0)).symm : (d3 x0 x0) = (d4 (d3 (d3 x0 x0) (d3 x0 x0)))).trans ((e924 (d3 x0 x0)).symm : (d4 (d3 (d3 x0 x0) (d3 x0 x0))) = (d2 (d4 (d3 x0 x0)) (d3 x0 x0)))).trans ((congrArg (fun (h : M) => (d2 h (d3 x0 x0))) (e1174 x0)) : (d2 (d4 (d3 x0 x0)) (d3 x0 x0)) = (d2 x0 (d3 x0 x0)))).trans ((e123 x0 x0) : (d2 x0 (d3 x0 x0)) = x0))
  have e1187 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 x0 h)) (e1177 x0).symm) : (d2 x0 x0) = (d2 x0 (d3 x0 x0))).trans ((e123 x0 x0) : (d2 x0 (d3 x0 x0)) = x0))
  have e1188 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e1177 x0).symm) : (op x0 x0) = (op x0 (d3 x0 x0))).trans ((e135 x0 x0) : (op x0 (d3 x0 x0)) = x0))
  have e1196 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((((e310 x0 x0).symm : (d1 x0 x0) = (d3 x0 (d2 (d2 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d3 x0 (d2 h x0))) (e1187 x0)) : (d3 x0 (d2 (d2 x0 x0) x0)) = (d3 x0 (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e1187 x0)) : (d3 x0 (d2 x0 x0)) = (d3 x0 x0))).trans ((e1177 x0) : (d3 x0 x0) = x0))
  have e1203 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((((congrArg (fun (h : M) => (d1 h x1)) (e1188 x0).symm) : (d1 x0 x1) = (d1 (op x0 x0) x1)).trans ((e163 x0 x0 x1) : (d1 (op x0 x0) x1) = (d3 x0 (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e1187 x0)) : (d3 x0 (d2 x0 x0)) = (d3 x0 x0))).trans ((e1177 x0) : (d3 x0 x0) = x0))
  have e1209 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d2 x0 x1) h)) (e1196 (op x0 x1)).symm) : (d2 (d2 x0 x1) (op x0 x1)) = (d2 (d2 x0 x1) (d1 (op x0 x1) (op x0 x1)))).trans ((e106 x0 x1 (op x0 x1)) : (d2 (d2 x0 x1) (d1 (op x0 x1) (op x0 x1))) = x1))
  have e1272 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e1209 x1 x0).symm : x0 = (d2 (d2 x1 x0) (op x1 x0))).trans ((congrArg (fun (h : M) => (d2 (d2 h x0) (op x1 x0))) (e1203 x1 x1).symm) : (d2 (d2 x1 x0) (op x1 x0)) = (d2 (d2 (d1 x1 x1) x0) (op x1 x0)))).trans ((e597 x1 x0) : (d2 (d2 (d1 x1 x1) x0) (op x1 x0)) = x1))
  intro ua ub
  exact (e1272 ua ua).symm.trans (e1272 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 (op x0 x2))) (op x0 x2))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x1 x1) (op x0 (op x0 x1)))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x1 x1) (op x0 (op x0 x1)))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 (op x2 x0)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 (op x2 x0)))) x0) = x2)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 (op c910 c900)) (op (op c910 c910) (op c900 (op c900 c910)))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 c900)) (op (op c910 c910) h)) c910)) s2_4) : (op (op (op c910 (op c910 c900)) (op (op c910 c910) (op c900 (op c900 c910)))) c910) = (op (op (op c910 (op c910 c900)) (op (op c910 c910) (op c901 (op c901 c910)))) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 (op c910 c900)) (op (op c910 c910) (op c901 (op c901 c910)))) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 (op x2 x0)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 (op x2 x0)))) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op x0 (op x0 x1))) := ⟨fun x0 x1 => (op (op x1 x1) (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 (op x1 x0))) = (d1 x1 x0) := fun x0 x1 => ((e14 x1 x0).symm : (op (op x0 x0) (op x1 (op x1 x0))) = (d1 x1 x0))
  have e26 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 (i1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e7 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op (i1 x1 x0) (op (i1 x1 x0) x0)))).trans ((e15 x0 (i1 x1 x0)) : (op (op x0 x0) (op (i1 x1 x0) (op (i1 x1 x0) x0))) = (d1 (i1 x1 x0) x0)))
  have e43 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) (d1 h x0)) x0)) (e8 x2 x0).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = (op (op (op x0 (op x0 x1)) (d1 (i1 (op x2 (op x2 x0)) x0) x0)) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e26 x0 (op x2 (op x2 x0))).symm) : (op (op (op x0 (op x0 x1)) (d1 (i1 (op x2 (op x2 x0)) x0) x0)) x0) = (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 (op x2 x0)))) x0))).trans ((e6 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op (op x0 x0) (op x2 (op x2 x0)))) x0) = x2))
  have e44 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x0)), (e43 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) x3 (e43 x0 x1 (op x3 x0))
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e45 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1))).trans ((e44 x1 (op x0 x1) x0) : (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1)) = x0))
  have e50 : ∀ (x0 x1 x3 : M), (d1 (op (op (op x0 (op x0 x1)) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (fun (h : M) => ⟨(d1 h x0), (e43 x0 x1 h)⟩) (d1 (op (op (op x0 (op x0 x1)) x3) x0) x0) x3 (e43 x0 x1 (op (op (op x0 (op x0 x1)) x3) x0))
  have e51 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e50 x0 x1 x2) : (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2)
  have e53 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 (i1 x0 x2))) (i1 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d1 x1 (i1 x0 x2))) (i1 x0 x2))) (e7 x0 x2).symm) : (op (op x0 (d1 x1 (i1 x0 x2))) (i1 x0 x2)) = (op (op (op (i1 x0 x2) (op (i1 x0 x2) x2)) (d1 x1 (i1 x0 x2))) (i1 x0 x2))).trans ((e43 (i1 x0 x2) x2 x1) : (op (op (op (i1 x0 x2) (op (i1 x0 x2) x2)) (d1 x1 (i1 x0 x2))) (i1 x0 x2)) = x1))
  have e64 : ∀ (x0 x1 : M), (d2 x0 (op (i1 x0 x1) x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op (i1 x0 x1) x1))) (e7 x0 x1).symm) : (d2 x0 (op (i1 x0 x1) x1)) = (d2 (op (i1 x0 x1) (op (i1 x0 x1) x1)) (op (i1 x0 x1) x1))).trans ((e48 (i1 x0 x1) (op (i1 x0 x1) x1)) : (d2 (op (i1 x0 x1) (op (i1 x0 x1) x1)) (op (i1 x0 x1) x1)) = (i1 x0 x1)))
  have e118 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 (i1 x0 x2)) (i1 x0 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (i1 x0 x2))) (fun (h : M) => ⟨(op x0 (d1 h (i1 x0 x2))), (e53 x0 h x2)⟩) (op x0 (d1 (op x3 (i1 x0 x2)) (i1 x0 x2))) x3 (e53 x0 (op x3 (i1 x0 x2)) x2)
  obtain ⟨d3, e119⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op x1 (d1 x0 (i1 x1 x2))) := ⟨fun x0 x1 x2 => (op x1 (d1 x0 (i1 x1 x2))), fun x0 x1 x2 => rfl⟩
  have e120 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (i1 x0 x2))) = (d3 x1 x0 x2) := fun x0 x1 x2 => ((e119 x1 x0 x2).symm : (op x0 (d1 x1 (i1 x0 x2))) = (d3 x1 x0 x2))
  have e121 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1 x2) (i1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 x2))) (e119 x0 x1 x2)) : (op (d3 x0 x1 x2) (i1 x1 x2)) = (op (op x1 (d1 x0 (i1 x1 x2))) (i1 x1 x2))).trans ((e53 x1 x0 x2) : (op (op x1 (d1 x0 (i1 x1 x2))) (i1 x1 x2)) = x0))
  have e122 : ∀ (x0 x1 x2 : M), (d3 (op x0 (i1 x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => (((e119 (op x0 (i1 x1 x2)) x1 x2) : (d3 (op x0 (i1 x1 x2)) x1 x2) = (op x1 (d1 (op x0 (i1 x1 x2)) (i1 x1 x2)))).trans ((e118 x1 x2 x0) : (op x1 (d1 (op x0 (i1 x1 x2)) (i1 x1 x2))) = x0))
  have e145 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 x1 x2)) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (i1 x1 x2))) (e121 x0 x1 x2).symm) : (d2 x0 (i1 x1 x2)) = (d2 (op (d3 x0 x1 x2) (i1 x1 x2)) (i1 x1 x2))).trans ((e48 (d3 x0 x1 x2) (i1 x1 x2)) : (d2 (op (d3 x0 x1 x2) (i1 x1 x2)) (i1 x1 x2)) = (d3 x0 x1 x2)))
  have e169 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1 x2) (d1 x0 (i1 x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x0 (i1 x1 x2)))) (e120 x1 x0 x2).symm) : (d2 (d3 x0 x1 x2) (d1 x0 (i1 x1 x2))) = (d2 (op x1 (d1 x0 (i1 x1 x2))) (d1 x0 (i1 x1 x2)))).trans ((e48 x1 (d1 x0 (i1 x1 x2))) : (d2 (op x1 (d1 x0 (i1 x1 x2))) (d1 x0 (i1 x1 x2))) = x1))
  have e244 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1) (op (i1 x0 x1) x2)) = x0 := fun x0 x1 x2 => (((((e48 (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0).symm : (op (i1 x0 x1) (op (i1 x0 x1) x2)) = (d2 (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e122 (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) x0 x1).symm) : (d2 (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) x0) = (d2 (d3 (op (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) (i1 x0 x1)) x0 x1) x0))).trans ((congrArg (fun (h : M) => (d2 (d3 (op (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) (i1 x0 x1)) x0 x1) h)) (e51 (i1 x0 x1) x2 x0).symm) : (d2 (d3 (op (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) (i1 x0 x1)) x0 x1) x0) = (d2 (d3 (op (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) (i1 x0 x1)) x0 x1) (d1 (op (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) (i1 x0 x1)) (i1 x0 x1))))).trans ((e169 (op (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) (i1 x0 x1)) x0 x1) : (d2 (d3 (op (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) (i1 x0 x1)) x0 x1) (d1 (op (op (op (i1 x0 x1) (op (i1 x0 x1) x2)) x0) (i1 x0 x1)) (i1 x0 x1))) = x0))
  have e250 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1)) (e244 x0 x2 x1).symm) : (i1 x0 x1) = (i1 (op (i1 x0 x2) (op (i1 x0 x2) x1)) x1)).trans ((e8 (i1 x0 x2) x1) : (i1 (op (i1 x0 x2) (op (i1 x0 x2) x1)) x1) = (i1 x0 x2)))
  have e268 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x0 x1)) x2) = x0 := fun x0 x1 x2 => (((e250 (op x0 (op x0 x1)) x1 x2).symm : (i1 (op x0 (op x0 x1)) x2) = (i1 (op x0 (op x0 x1)) x1)).trans ((e8 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0))
  obtain ⟨d4, e309⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e311 : ∀ (x0 x1 : M), (i1 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e309 x0)) : (i1 (d4 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e268 x0 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e333 : ∀ (x0 x1 : M), (d2 (d4 x0) (op x0 x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 (d4 x0) (op h x1))) (e311 x0 x1).symm) : (d2 (d4 x0) (op x0 x1)) = (d2 (d4 x0) (op (i1 (d4 x0) x1) x1))).trans ((e64 (d4 x0) x1) : (d2 (d4 x0) (op (i1 (d4 x0) x1) x1)) = (i1 (d4 x0) x1))).trans ((e311 x0 x1) : (i1 (d4 x0) x1) = x0))
  have e388 : ∀ (x0 x1 x2 : M), (d2 (d4 x0) (d3 x1 x0 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d4 x0) h)) (e120 x0 x1 x2).symm) : (d2 (d4 x0) (d3 x1 x0 x2)) = (d2 (d4 x0) (op x0 (d1 x1 (i1 x0 x2))))).trans ((e333 x0 (d1 x1 (i1 x0 x2))) : (d2 (d4 x0) (op x0 (d1 x1 (i1 x0 x2)))) = x0))
  have e411 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d4 x0) h)) (e122 x1 x0 x0).symm) : (d2 (d4 x0) x1) = (d2 (d4 x0) (d3 (op x1 (i1 x0 x0)) x0 x0))).trans ((e388 x0 (op x1 (i1 x0 x0)) x0) : (d2 (d4 x0) (d3 (op x1 (i1 x0 x0)) x0 x0)) = x0))
  have e415 : ∀ (x1 x2 : M), (d4 (d2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d4 h), (e411 h x1)⟩) (d4 (d2 x2 x1)) x2 (e411 (d2 x2 x1) x1)
  have e416 : ∀ (x0 x1 : M), (d4 (d2 x0 x1)) = x0 := fun x0 x1 => ((e415 x1 x0) : (d4 (d2 x0 x1)) = x0)
  have e418 : ∀ (x0 x1 x2 : M), (d3 (d4 x0) x1 x2) = x0 := fun x0 x1 x2 => (((e145 (d4 x0) x1 x2).symm : (d3 (d4 x0) x1 x2) = (d2 (d4 x0) (i1 x1 x2))).trans ((e411 x0 (i1 x1 x2)) : (d2 (d4 x0) (i1 x1 x2)) = x0))
  have e427 : ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (d4 x1) := fun x0 x1 x2 => (((e416 (d3 x0 x1 x2) (d1 x0 (i1 x1 x2))).symm : (d3 x0 x1 x2) = (d4 (d2 (d3 x0 x1 x2) (d1 x0 (i1 x1 x2))))).trans ((congrArg (fun (h : M) => (d4 h)) (e169 x0 x1 x2)) : (d4 (d2 (d3 x0 x1 x2) (d1 x0 (i1 x1 x2)))) = (d4 x1)))
  have e457 : ∀ (x0 x1 : M), (d4 x0) = x1 := fun x0 x1 => (((e427 (d4 x1) x0 x0).symm : (d4 x0) = (d3 (d4 x1) x0 x0)).trans ((e418 x1 x0 x0) : (d3 (d4 x1) x0 x0) = x1))
  intro ua ub
  exact (e457 ua ua).symm.trans (e457 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x1 x1) (op x0 (op x0 x1)))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

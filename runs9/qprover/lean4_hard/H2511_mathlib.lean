import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x0 x0) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x0 x0) x1)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c900) (op (op c900 c900) c910)) = (op (op (op c910 c911) c901) (op (op c901 c901) c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op (op x2 x2) x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op (op x2 x2) x0)) x0) x0) = x2)
    have s2_4 : (op (op (op c910 c911) c900) (op (op c900 c900) c910)) = (op (op (op c910 c911) c901) (op (op c901 c901) c910)) := (hyp : (op (op (op c910 c911) c900) (op (op c900 c900) c910)) = (op (op (op c910 c911) c901) (op (op c901 c901) c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 c911) c900) (op (op c900 c900) c910)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op (op c910 c911) c900) (op (op c900 c900) c910)) c910) c910) = (op (op (op (op (op c910 c911) c901) (op (op c901 c901) c910)) c910) c910))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 c911) c901) (op (op c901 c901) c910)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) (i1 x3 x1 x2)) (op (op (i1 x3 x1 x2) (i1 x3 x1 x2)) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) (op (op x0 x0) x1))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) (op (op x0 x0) x1))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x2) x0) (op (op x0 x0) x1)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x2) x0) (op (op x0 x0) x1)) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x2) x0) (op (op x0 x0) x1)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op (op x2 x2) x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op (op x2 x2) x0)) x0) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x2) (op (op x2 x2) x0)) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x1) x2) (op (op x2 x2) x0)) x0 x1) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (i1 x3 x0 x1)) (op (op (i1 x3 x0 x1) (i1 x3 x0 x1)) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op (op h h) x0)), (e6 x0 x1 h)⟩) (op (op (op x0 x1) (i1 x3 x0 x1)) (op (op (i1 x3 x0 x1) (i1 x3 x0 x1)) x0)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) (op (op x0 x0) x1)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) (op (op x0 x0) x1)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op (op x2 x2) x0)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 x1) x2) (op (op x2 x2) x0)) = (d1 x2 x0 x1))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 x2) (i1 x0 x1 x2)) (op (op (i1 x0 x1 x2) (i1 x0 x1 x2)) x1))).trans ((e7 x1 x2 x0) : (op (op (op x1 x2) (i1 x0 x1 x2)) (op (op (i1 x0 x1 x2) (i1 x0 x1 x2)) x1)) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op (op x1 x2) x0) (op (op x0 x0) x1)) x1) x1)).trans ((e4 x1 x2 x0) : (op (op (op (op (op x1 x2) x0) (op (op x0 x0) x1)) x1) x1) = x0))
  have e19 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e18 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e18 (op x3 x1) x1 x2)
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e20 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e18 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e23 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e20 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e19 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e25 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e18 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e18 (op (op x3 x1) x1) x1 x2)
  have e26 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e25 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e27 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e18 (i1 x0 x1 x2) x1 x2).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e11 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e34 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e23 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e18 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) x1) x1) = (d2 x0 x1)))
  have e45 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e18 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e26 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e57 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1 x2) (op (op x1 x1) x0)) = (d1 x1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 x1) x0))) (e27 x0 x1 x2)) : (op (i1 x0 x1 x2) (op (op x1 x1) x0)) = (op (op (op x0 x1) x1) (op (op x1 x1) x0))).trans ((e9 x0 x1 x1) : (op (op (op x0 x1) x1) (op (op x1 x1) x0)) = (d1 x1 x0 x1)))
  have e59 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (i1 x0 x0 x2)) = (d1 x0 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e27 x0 x0 x2)) : (op (op (op x0 x1) x0) (i1 x0 x0 x2)) = (op (op (op x0 x1) x0) (op (op x0 x0) x0))).trans ((e9 x0 x1 x0) : (op (op (op x0 x1) x0) (op (op x0 x0) x0)) = (d1 x0 x0 x1)))
  have e65 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((e23 (d1 x0 x1 x2) x1).symm : (d1 x0 x1 x2) = (d2 (op (d1 x0 x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e34 x0 x1 x2)) : (d2 (op (d1 x0 x1 x2) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e187 : ∀ (x0 x1 x2 : M), (op (i1 x0 x0 x1) (i1 x0 x0 x2)) = (d1 x0 x0 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 x0 x1) h)) (e27 x0 x0 x2)) : (op (i1 x0 x0 x1) (i1 x0 x0 x2)) = (op (i1 x0 x0 x1) (op (op x0 x0) x0))).trans ((e57 x0 x0 x1) : (op (i1 x0 x0 x1) (op (op x0 x0) x0)) = (d1 x0 x0 x0)))
  have e197 : ∀ (x0 x1 x2 : M), (i1 x0 x0 x1) = (d2 (d1 x0 x0 x0) (i1 x0 x0 x2)) := fun x0 x1 x2 => (((e23 (i1 x0 x0 x1) (i1 x0 x0 x2)).symm : (i1 x0 x0 x1) = (d2 (op (i1 x0 x0 x1) (i1 x0 x0 x2)) (i1 x0 x0 x2))).trans ((congrArg (fun (h : M) => (d2 h (i1 x0 x0 x2))) (e187 x0 x1 x2)) : (d2 (op (i1 x0 x0 x1) (i1 x0 x0 x2)) (i1 x0 x0 x2)) = (d2 (d1 x0 x0 x0) (i1 x0 x0 x2))))
  have e206 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x0 x1) = (d2 (d1 x0 x0 x2) (i1 x0 x0 x3)) := fun x0 x1 x2 x3 => (((e197 x0 x1 x3) : (i1 x0 x0 x1) = (d2 (d1 x0 x0 x0) (i1 x0 x0 x3))).trans ((congrArg (fun (h : M) => (d2 h (i1 x0 x0 x3))) (e45 x0 x0 x0 x2)) : (d2 (d1 x0 x0 x0) (i1 x0 x0 x3)) = (d2 (d1 x0 x0 x2) (i1 x0 x0 x3))))
  have e228 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x0 x1) (i1 x0 x0 x2)) = (op (op x0 x0) x0) := fun x0 x1 x2 => (((e206 x0 x0 x1 x2).symm : (d2 (d1 x0 x0 x1) (i1 x0 x0 x2)) = (i1 x0 x0 x0)).trans ((e27 x0 x0 x0) : (i1 x0 x0 x0) = (op (op x0 x0) x0)))
  have e359 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x0 x1) (i1 x0 x0 x2)) = (op (op x0 x1) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x0 x2))) (e59 x0 x1 x2).symm) : (d2 (d1 x0 x0 x1) (i1 x0 x0 x2)) = (d2 (op (op (op x0 x1) x0) (i1 x0 x0 x2)) (i1 x0 x0 x2))).trans ((e23 (op (op x0 x1) x0) (i1 x0 x0 x2)) : (d2 (op (op (op x0 x1) x0) (i1 x0 x0 x2)) (i1 x0 x0 x2)) = (op (op x0 x1) x0)))
  have e497 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (op (op x0 x1) x0) := fun x0 x1 => (((e228 x0 x1 x0).symm : (op (op x0 x0) x0) = (d2 (d1 x0 x0 x1) (i1 x0 x0 x0))).trans ((e359 x0 x1 x0) : (d2 (d1 x0 x0 x1) (i1 x0 x0 x0)) = (op (op x0 x1) x0)))
  have e503 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e23 (op x0 x0) x0).symm : (op x0 x0) = (d2 (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e497 x0 x1)) : (d2 (op (op x0 x0) x0) x0) = (d2 (op (op x0 x1) x0) x0))).trans ((e23 (op x0 x1) x0) : (d2 (op (op x0 x1) x0) x0) = (op x0 x1)))
  have e533 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e503 x0 x1)) : (d2 (op x0 x0) x1) = (d2 (op x0 x1) x1)).trans ((e23 x0 x1) : (d2 (op x0 x1) x1) = x0))
  have e534 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x0) x1) := fun x0 x1 x2 => (((e27 x0 x1 x2) : (i1 x0 x1 x2) = (op (op x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e503 x0 x1).symm) : (op (op x0 x1) x1) = (op (op x0 x0) x1)))
  have e587 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e503 x0 x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 x0) x2)).trans ((e533 x0 x2) : (d2 (op x0 x0) x2) = x0))
  have e646 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e587 x0 x2 x1).symm) : (op x0 x1) = (op (d2 (op x0 x2) x1) x1)).trans ((e22 (op x0 x2) x1) : (op (d2 (op x0 x2) x1) x1) = (op x0 x2)))
  have e647 : ∀ (x0 x1 x2 x3 : M), (d2 (i1 x0 x1 x2) x3) = (op x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x3)) (e27 x0 x1 x2)) : (d2 (i1 x0 x1 x2) x3) = (d2 (op (op x0 x1) x1) x3)).trans ((e587 (op x0 x1) x1 x3) : (d2 (op (op x0 x1) x1) x3) = (op x0 x1)))
  have e651 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 x1) x2 x3) = (d2 x0 x2) := fun x0 x1 x2 x3 => (((e65 (op x0 x1) x2 x3) : (d1 (op x0 x1) x2 x3) = (d2 (d2 (op x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e587 x0 x1 x2)) : (d2 (d2 (op x0 x1) x2) x2) = (d2 x0 x2)))
  have e858 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (op (op x0 x0) x3) := fun x0 x1 x2 x3 => (((e534 x0 x1 x2) : (i1 x0 x1 x2) = (op (op x0 x0) x1)).trans ((e646 (op x0 x0) x1 x3) : (op (op x0 x0) x1) = (op (op x0 x0) x3)))
  have e893 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((((e65 (i1 x0 x1 x2) x3 x4) : (d1 (i1 x0 x1 x2) x3 x4) = (d2 (d2 (i1 x0 x1 x2) x3) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e647 x0 x1 x2 x3)) : (d2 (d2 (i1 x0 x1 x2) x3) x3) = (d2 (op x0 x1) x3))).trans ((e587 x0 x1 x3) : (d2 (op x0 x1) x3) = x0))
  have e905 : ∀ (x1 x2 x3 x4 x5 : M), (i1 (d1 x5 x3 x4) x1 x2) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x3 x4)) (fun (h : M) => ⟨(i1 h x1 x2), (e893 h x1 x2 x3 x4)⟩) (i1 (d1 x5 x3 x4) x1 x2) x5 (e893 (d1 x5 x3 x4) x1 x2 x3 x4)
  have e906 : ∀ (x0 x1 x2 x3 x4 : M), (i1 (d1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((e905 x3 x4 x1 x2 x0) : (i1 (d1 x0 x1 x2) x3 x4) = x0)
  have e1602 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x0) = (i1 (op x0 x1) x2 x3) := fun x0 x1 x2 x3 => ((((e651 x0 x1 x0 x1).symm : (d2 x0 x0) = (d1 (op x0 x1) x0 x1)).trans ((e9 x0 x1 (op x0 x1)).symm : (d1 (op x0 x1) x0 x1) = (op (op (op x0 x1) (op x0 x1)) (op (op (op x0 x1) (op x0 x1)) x0)))).trans ((e858 (op x0 x1) x2 x3 (op (op (op x0 x1) (op x0 x1)) x0)).symm : (op (op (op x0 x1) (op x0 x1)) (op (op (op x0 x1) (op x0 x1)) x0)) = (i1 (op x0 x1) x2 x3)))
  have e2005 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((((e587 (op x0 x1) x2 (op (op x0 x1) x2)).symm : (op x0 x1) = (d2 (op (op x0 x1) x2) (op (op x0 x1) x2))).trans ((e1602 (op (op x0 x1) x2) (op (op x2 x2) x0) x0 x0) : (d2 (op (op x0 x1) x2) (op (op x0 x1) x2)) = (i1 (op (op (op x0 x1) x2) (op (op x2 x2) x0)) x0 x0))).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e9 x0 x1 x2)) : (i1 (op (op (op x0 x1) x2) (op (op x2 x2) x0)) x0 x0) = (i1 (d1 x2 x0 x1) x0 x0))).trans ((e906 x2 x0 x1 x0 x0) : (i1 (d1 x2 x0 x1) x0 x0) = x2))
  intro ua ub
  exact (e2005 ua ua ua).symm.trans (e2005 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x0 x0) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

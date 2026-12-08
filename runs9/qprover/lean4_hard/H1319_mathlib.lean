import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) x0) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op (op c910 c900) c911) c910) c900) = (op (op (op (op c910 c901) c911) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) = x1)
    have s2_4 : (op (op (op (op c910 c900) c911) c910) c900) = (op (op (op (op c910 c901) c911) c910) c901) := (hyp : (op (op (op (op c910 c900) c911) c910) c900) = (op (op (op (op c910 c901) c911) c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op (op (op (op c910 c900) c911) c910) c900) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op (op (op c910 c900) c911) c910) c900) c910) c910) = (op (op (op (op (op (op c910 c901) c911) c910) c901) c910) c910))).trans ((s2_3 c910 c901 c911) : (op (op (op (op (op (op c910 c901) c911) c910) c901) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (op x1 (i1 x3 x1 x2)) x2) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x1 x0) x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x1 x0) x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x1 x0) x2) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op (op x1 x0) x2) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op (op x1 x0) x2) x1) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x0 x1) x2) x0) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op (op (op x0 x1) x2) x0) x1) x0 x2) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (i1 x3 x0 x2)) x2) x0) (i1 x3 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op (op (op x0 h) x2) x0) h), (e6 x0 h x2)⟩) (op (op (op (op x0 (i1 x3 x0 x2)) x2) x0) (i1 x3 x0 x2)) x3 (e6 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op (op x1 x0) x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op (op x1 x0) x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x0) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op (op x0 x1) x2) x0) x1) = (d1 x1 x0 x2))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op (op x1 (i1 x0 x1 x2)) x2) x1) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op (op (op x1 (i1 x0 x1 x2)) x2) x1) (i1 x0 x1 x2)) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x0 x2).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op (op (op x1 x0) x2) x1) x0) x1) x1)).trans ((e4 x1 x0 x2) : (op (op (op (op (op (op x1 x0) x2) x1) x0) x1) x1) = x0))
  have e17 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e16 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e16 (op x3 x1) x1 x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d2 x0 x1))
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e16 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e17 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e17 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e23 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e16 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e16 (op (op x3 x1) x1) x1 x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e23 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e25 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e16 (i1 x0 x1 x2) x1 x2).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e11 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e34 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e21 (d1 x0 x1 x0) x1).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e19 x0 x1)) : (d2 (op (d1 x0 x1 x0) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e39 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e21 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d2 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e22 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d2 x0 x1)))
  have e42 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) x0 x2) = (op (op x0 x0) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e9 x0 x0 x1).symm) : (d1 (d1 x0 x0 x1) x0 x2) = (d1 (op (op (op (op x0 x0) x1) x0) x0) x0 x2)).trans ((e24 (op (op x0 x0) x1) x0 x2) : (d1 (op (op (op (op x0 x0) x1) x0) x0) x0 x2) = (op (op x0 x0) x1)))
  have e44 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e24 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e45 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e24 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (d1 x0 x1 x0) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e19 x0 x1)) : (d1 (op (op (d1 x0 x1 x0) x1) x1) x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e20 x0 x1)) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e48 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e44 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e57 : ∀ (x0 x1 x2 : M), (op (i1 (op x0 x1) x0 x2) x1) = (d1 x1 x0 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e25 (op x0 x1) x0 x2)) : (op (i1 (op x0 x1) x0 x2) x1) = (op (op (op (op x0 x1) x0) x0) x1)).trans ((e9 x0 x1 x0) : (op (op (op (op x0 x1) x0) x0) x1) = (d1 x1 x0 x0)))
  have e71 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x1) = (op (op x0 x0) x2) := fun x0 x1 x2 => ((((e42 x0 x1 x0).symm : (op (op x0 x0) x1) = (d1 (d1 x0 x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e44 x0 x0 x2 x1).symm) : (d1 (d1 x0 x0 x1) x0 x0) = (d1 (d1 x0 x0 x2) x0 x0))).trans ((e42 x0 x2 x0) : (d1 (d1 x0 x0 x2) x0 x0) = (op (op x0 x0) x2)))
  have e72 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (op (op x0 x0) x1) := fun x0 x1 => ((((e42 x0 x0 x0).symm : (op (op x0 x0) x0) = (d1 (d1 x0 x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e45 x0 x0 x1)) : (d1 (d1 x0 x0 x0) x0 x0) = (d1 (d1 x0 x0 x1) x0 x0))).trans ((e42 x0 x1 x0) : (d1 (d1 x0 x0 x1) x0 x0) = (op (op x0 x0) x1)))
  have e78 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x0) x1) x2) = (op x0 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e71 x0 x2 x1).symm) : (d2 (op (op x0 x0) x1) x2) = (d2 (op (op x0 x0) x2) x2)).trans ((e21 (op x0 x0) x2) : (d2 (op (op x0 x0) x2) x2) = (op x0 x0)))
  have e79 : ∀ (x0 x1 x2 : M), (i1 x0 x0 x1) = (op (op x0 x0) x2) := fun x0 x1 x2 => (((e25 x0 x0 x1) : (i1 x0 x0 x1) = (op (op x0 x0) x0)).trans ((e71 x0 x0 x2) : (op (op x0 x0) x0) = (op (op x0 x0) x2)))
  have e91 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x0 x1) x2 x3) = (d2 (op x0 x0) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x2 x3)) (e79 x0 x1 x2)) : (d1 (i1 x0 x0 x1) x2 x3) = (d1 (op (op x0 x0) x2) x2 x3)).trans ((e39 (op x0 x0) x2 x3) : (d1 (op (op x0 x0) x2) x2 x3) = (d2 (op x0 x0) x2)))
  have e134 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x1) x0) = (i1 (op x1 x0) x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e57 x1 x0 x2).symm) : (d2 (d1 x0 x1 x1) x0) = (d2 (op (i1 (op x1 x0) x1 x2) x0) x0)).trans ((e21 (i1 (op x1 x0) x1 x2) x0) : (d2 (op (i1 (op x1 x0) x1 x2) x0) x0) = (i1 (op x1 x0) x1 x2)))
  have e245 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 x0 x1 x2) x0) = (i1 (op x1 x0) x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x0)) (e44 x0 x1 x1 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (d1 x0 x1 x1) x0)).trans ((e134 x0 x1 x3) : (d2 (d1 x0 x1 x1) x0) = (i1 (op x1 x0) x1 x3)))
  have e249 : ∀ (x0 x1 x2 : M), (d1 (d2 (d1 x0 x1 x1) x0) x1 x2) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e134 x0 x1 x0)) : (d1 (d2 (d1 x0 x1 x1) x0) x1 x2) = (d1 (i1 (op x1 x0) x1 x0) x1 x2)).trans ((e48 (op x1 x0) x1 x0 x2) : (d1 (i1 (op x1 x0) x1 x0) x1 x2) = (op x1 x0)))
  have e407 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e57 x1 x0 x0).symm : (d1 x0 x1 x1) = (op (i1 (op x1 x0) x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e245 x0 x1 x2 x0).symm) : (op (i1 (op x1 x0) x1 x0) x0) = (op (d2 (d1 x0 x1 x2) x0) x0))).trans ((e20 (d1 x0 x1 x2) x0) : (op (d2 (d1 x0 x1 x2) x0) x0) = (d1 x0 x1 x2)))
  have e441 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d1 x0 x1 x1) := fun x0 x1 => (((e34 x0 x1).symm : (d2 (d2 x0 x1) x1) = (d1 x0 x1 x0)).trans ((e407 x0 x1 x0).symm : (d1 x0 x1 x0) = (d1 x0 x1 x1)))
  have e484 : ∀ (x0 x1 : M), (op x0 (d1 x0 x0 x1)) = (d2 x0 x0) := fun x0 x1 => (((((e249 (d1 x0 x0 x1) x0 x0).symm : (op x0 (d1 x0 x0 x1)) = (d1 (d2 (d1 (d1 x0 x0 x1) x0 x0) (d1 x0 x0 x1)) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (d2 h (d1 x0 x0 x1)) x0 x0)) (e42 x0 x1 x0)) : (d1 (d2 (d1 (d1 x0 x0 x1) x0 x0) (d1 x0 x0 x1)) x0 x0) = (d1 (d2 (op (op x0 x0) x1) (d1 x0 x0 x1)) x0 x0))).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e78 x0 x1 (d1 x0 x0 x1))) : (d1 (d2 (op (op x0 x0) x1) (d1 x0 x0 x1)) x0 x0) = (d1 (op x0 x0) x0 x0))).trans ((e39 x0 x0 x0) : (d1 (op x0 x0) x0 x0) = (d2 x0 x0)))
  have e504 : ∀ (x0 x1 : M), (i1 x0 x0 x1) = (d2 (op x0 x0) (op x0 x0)) := fun x0 x1 => (((e79 x0 x1 (d1 (op x0 x0) (op x0 x0) x0)) : (i1 x0 x0 x1) = (op (op x0 x0) (d1 (op x0 x0) (op x0 x0) x0))).trans ((e484 (op x0 x0) x0) : (op (op x0 x0) (d1 (op x0 x0) (op x0 x0) x0)) = (d2 (op x0 x0) (op x0 x0))))
  have e521 : ∀ (x0 x1 : M), (i1 (op x0 x0) (op x0 x0) x1) = (op x0 x0) := fun x0 x1 => (((((e504 (op x0 x0) x1) : (i1 (op x0 x0) (op x0 x0) x1) = (d2 (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d2 h (op (op x0 x0) (op x0 x0)))) (e71 x0 (op x0 x0) x0)) : (d2 (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))) = (d2 (op (op x0 x0) x0) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (d2 (op (op x0 x0) x0) h)) (e72 x0 (op x0 x0)).symm) : (d2 (op (op x0 x0) x0) (op (op x0 x0) (op x0 x0))) = (d2 (op (op x0 x0) x0) (op (op x0 x0) x0)))).trans ((e78 x0 x0 (op (op x0 x0) x0)) : (d2 (op (op x0 x0) x0) (op (op x0 x0) x0)) = (op x0 x0)))
  have e568 : ∀ (x0 x1 x2 : M), (d1 (op x0 x0) x1 x2) = (op x0 x0) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d1 h x1 x2)) (e521 x0 x0).symm) : (d1 (op x0 x0) x1 x2) = (d1 (i1 (op x0 x0) (op x0 x0) x0) x1 x2)).trans ((e91 (op x0 x0) x0 x1 x2) : (d1 (i1 (op x0 x0) (op x0 x0) x0) x1 x2) = (d2 (op (op x0 x0) (op x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e72 x0 (op x0 x0)).symm) : (d2 (op (op x0 x0) (op x0 x0)) x1) = (d2 (op (op x0 x0) x0) x1))).trans ((e78 x0 x0 x1) : (d2 (op (op x0 x0) x0) x1) = (op x0 x0)))
  have e575 : ∀ (x0 : M), (op x0 x0) = (d2 x0 x0) := fun x0 => (((e568 x0 x0 x0).symm : (op x0 x0) = (d1 (op x0 x0) x0 x0)).trans ((e39 x0 x0 x0) : (d1 (op x0 x0) x0 x0) = (d2 x0 x0)))
  have e585 : ∀ (x0 : M), (d1 x0 x0 x0) = x0 := fun x0 => ((((e441 x0 x0).symm : (d1 x0 x0 x0) = (d2 (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e575 x0).symm) : (d2 (d2 x0 x0) x0) = (d2 (op x0 x0) x0))).trans ((e21 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e586 : ∀ (x0 x1 : M), (i1 x0 x0 x1) = x0 := fun x0 x1 => ((((e25 x0 x0 x1) : (i1 x0 x0 x1) = (op (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e575 x0)) : (op (op x0 x0) x0) = (op (d2 x0 x0) x0))).trans ((e20 x0 x0) : (op (d2 x0 x0) x0) = x0))
  have e591 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = x0 := fun x0 x1 => (((e44 x0 x0 x0 x1).symm : (d1 x0 x0 x1) = (d1 x0 x0 x0)).trans ((e585 x0) : (d1 x0 x0 x0) = x0))
  have e593 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e575 x0).symm) : (op (d2 x0 x0) x1) = (op (op x0 x0) x1)).trans ((e79 x0 x0 x1).symm : (op (op x0 x0) x1) = (i1 x0 x0 x0))).trans ((e586 x0 x0) : (i1 x0 x0 x0) = x0))
  have e594 : ∀ (x1 x2 : M), (d2 (op x2 x1) (op x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(d2 h h), (e593 h x1)⟩) (d2 (op x2 x1) (op x2 x1)) x2 (e593 (op x2 x1) x1)
  have e595 : ∀ (x0 x1 : M), (d2 (op x0 x1) (op x0 x1)) = x0 := fun x0 x1 => ((e594 x1 x0) : (d2 (op x0 x1) (op x0 x1)) = x0)
  have e597 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => (((e21 (d2 x0 x0) x1).symm : (d2 x0 x0) = (d2 (op (d2 x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e593 x0 x1)) : (d2 (op (d2 x0 x0) x1) x1) = (d2 x0 x1)))
  have e621 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e595 x0 x2).symm) : (op x0 x1) = (op (d2 (op x0 x2) (op x0 x2)) x1)).trans ((e593 (op x0 x2) x1) : (op (d2 (op x0 x2) (op x0 x2)) x1) = (op x0 x2)))
  have e629 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x0)) (e597 x0 x1).symm) : (d2 (d2 x0 x1) x0) = (d2 (d2 x0 x0) x0)).trans ((e441 x0 x0) : (d2 (d2 x0 x0) x0) = (d1 x0 x0 x0))).trans ((e591 x0 x0) : (d1 x0 x0 x0) = x0))
  have e631 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e597 x0 x1).symm) : (op (d2 x0 x1) x2) = (op (d2 x0 x0) x2)).trans ((e593 x0 x2) : (op (d2 x0 x0) x2) = x0))
  have e632 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((e597 (op x0 x1) x2).symm : (d2 (op x0 x1) x2) = (d2 (op x0 x1) (op x0 x1))).trans ((e595 x0 x1) : (d2 (op x0 x1) (op x0 x1)) = x0))
  have e650 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0 x0) := fun x0 x1 => (((e621 x0 x0 x1).symm : (op x0 x1) = (op x0 x0)).trans ((e575 x0) : (op x0 x0) = (d2 x0 x0)))
  have e689 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e629 x0 x2).symm) : (op x0 x1) = (op (d2 (d2 x0 x2) x0) x1)).trans ((e631 (d2 x0 x2) x0 x1) : (op (d2 (d2 x0 x2) x0) x1) = (d2 x0 x2)))
  have e697 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = x1 := fun x0 x1 x2 => ((((((e9 x1 x0 x2).symm : (d1 x0 x1 x2) = (op (op (op (op x1 x0) x2) x1) x0)).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (e650 (op x1 x0) x2)) : (op (op (op (op x1 x0) x2) x1) x0) = (op (op (d2 (op x1 x0) (op x1 x0)) x1) x0))).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (e632 x1 x0 (op x1 x0))) : (op (op (d2 (op x1 x0) (op x1 x0)) x1) x0) = (op (op x1 x1) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e575 x1)) : (op (op x1 x1) x0) = (op (d2 x1 x1) x0))).trans ((e631 x1 x1 x0) : (op (d2 x1 x1) x0) = x1))
  have e706 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e697 x1 x0 x0).symm : x0 = (d1 x1 x0 x0)).trans ((e441 x1 x0).symm : (d1 x1 x0 x0) = (d2 (d2 x1 x0) x0))).trans ((e689 (d2 x1 x0) x0 x0).symm : (d2 (d2 x1 x0) x0) = (op (d2 x1 x0) x0))).trans ((e631 x1 x0 x0) : (op (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e706 ua ua).symm.trans (e706 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x2 (op (op x1 x1) (op x1 x0)))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x2 (op (op x1 x1) (op x1 x0)))) x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 (op (op c910 c910) (op c910 c900)))) = (op c901 (op c911 (op (op c910 c910) (op c910 c901)))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x2 (op (op x0 x0) (op x0 x1)))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x2 (op (op x0 x0) (op x0 x1)))) x0)) = x1)
    have s2_4 : (op c900 (op c911 (op (op c910 c910) (op c910 c900)))) = (op c901 (op c911 (op (op c910 c910) (op c910 c901)))) := (hyp : (op c900 (op c911 (op (op c910 c910) (op c910 c900)))) = (op c901 (op c911 (op (op c910 c910) (op c910 c901)))))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op c910 c910) (op (op c900 (op c911 (op (op c910 c910) (op c910 c900)))) c910))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h c910))) s2_4) : (op (op c910 c910) (op (op c900 (op c911 (op (op c910 c910) (op c910 c900)))) c910)) = (op (op c910 c910) (op (op c901 (op c911 (op (op c910 c910) (op c910 c901)))) c910)))).trans ((s2_3 c910 c901 c911) : (op (op c910 c910) (op (op c901 (op c911 (op (op c910 c910) (op c910 c901)))) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op x2 (op (op x1 x1) (op x1 (i1 x3 x1 x2))))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 (op (op x1 x1) (op x1 x0))))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 (op (op x1 x1) (op x1 x0))))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x2 (op (op x1 x1) (op x1 x0)))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op x2 (op (op x1 x1) (op x1 x0)))) x1 x2) x0 (e2 x1 x2 (op x0 (op x2 (op (op x1 x1) (op x1 x0)))))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x2 (op (op x0 x0) (op x0 x1)))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x2 (op (op x0 x0) (op x0 x1)))) x0)) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 (op (op x2 x2) (op x2 x0)))) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op x1 (op (op x2 x2) (op x2 x0)))) x2 x1) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2 x1) (op x1 (op (op x2 x2) (op x2 (i1 x3 x2 x1))))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x1)) (fun (h : M) => ⟨(op h (op x1 (op (op x2 x2) (op x2 h)))), (e6 h x1 x2)⟩) (op (i1 x3 x2 x1) (op x1 (op (op x2 x2) (op x2 (i1 x3 x2 x1))))) x3 (e6 (i1 x3 x2 x1) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op x1 (op (op x2 x2) (op x2 x0)))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op (op x2 x2) (op x2 x0)))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x2) (op x2 x0)))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op x1 (op (op x2 x2) (op x2 x0)))) = (d1 x0 x1 x2))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (i1 x0 x1 x2) (op x2 (op (op x1 x1) (op x1 (i1 x0 x1 x2)))))).trans ((e7 x2 x1 x0) : (op (i1 x0 x1 x2) (op x2 (op (op x1 x1) (op x1 (i1 x0 x1 x2))))) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d1 x1 x2 x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x0))) (e9 x1 x2 x0).symm) : (op (op x0 x0) (op (d1 x1 x2 x0) x0)) = (op (op x0 x0) (op (op x1 (op x2 (op (op x0 x0) (op x0 x1)))) x0))).trans ((e4 x0 x1 x2) : (op (op x0 x0) (op (op x1 (op x2 (op (op x0 x0) (op x0 x1)))) x0)) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op (d1 (op (op x0 x0) x3) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e17 x0 h x2)⟩) (op (d1 (op (op x0 x0) x3) x2 x0) x0) x3 (e17 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e19 x1 x0)) : (op (op x0 x0) (d2 x1 x0)) = (op (op x0 x0) (op (d1 x1 x1 x0) x0))).trans ((e17 x0 x1 x1) : (op (op x0 x0) (op (d1 x1 x1 x0) x0)) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e19 (op (op x0 x0) x1) x0) : (d2 (op (op x0 x0) x1) x0) = (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1) x0) x0)).trans ((e18 x0 (op (op x0 x0) x1) x1) : (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1) x0) x0) = x1))
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x0) (op x3 x0)) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op h x0))) (fun (h : M) => ⟨(d1 h x2 x0), (e17 x0 h x2)⟩) (d1 (op (op x0 x0) (op x3 x0)) x2 x0) x3 (e17 x0 (op (op x0 x0) (op x3 x0)) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x0) (op x1 x0)) x2 x0) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op (op x0 x0) (op x1 x0)) x2 x0) = x1)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x1 x1) (op x0 x1)) := fun x0 x1 x2 => (((e17 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op (op x1 x1) (op (d1 (i1 x0 x1 x2) x2 x1) x1))).trans ((congrArg (fun (h : M) => (op (op x1 x1) (op h x1))) (e11 x0 x1 x2)) : (op (op x1 x1) (op (d1 (i1 x0 x1 x2) x2 x1) x1)) = (op (op x1 x1) (op x0 x1))))
  have e32 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d2 x0 x2) := fun x0 x1 x2 => (((e22 x2 (op (d1 x0 x1 x2) x2)).symm : (op (d1 x0 x1 x2) x2) = (d2 (op (op x2 x2) (op (d1 x0 x1 x2) x2)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e17 x2 x0 x1)) : (d2 (op (op x2 x2) (op (d1 x0 x1 x2) x2)) x2) = (d2 x0 x2)))
  have e44 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e25 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (op (op x1 x1) (op (d1 x0 x0 x1) x1)) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op (op x1 x1) h) x2 x1)) (e20 x0 x1)) : (d1 (op (op x1 x1) (op (d1 x0 x0 x1) x1)) x2 x1) = (d1 (op (op x1 x1) (d2 x0 x1)) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e21 x1 x0)) : (d1 (op (op x1 x1) (d2 x0 x1)) x2 x1) = (d1 x0 x2 x1)))
  have e58 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (i1 x0 x0 x2))) = (d1 x0 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e26 x0 x0 x2)) : (op x0 (op x1 (i1 x0 x0 x2))) = (op x0 (op x1 (op (op x0 x0) (op x0 x0))))).trans ((e9 x0 x1 x0) : (op x0 (op x1 (op (op x0 x0) (op x0 x0)))) = (d1 x0 x1 x0)))
  have e62 : ∀ (x0 x1 x2 : M), (op (i1 x0 x0 x1) (d2 x2 (op x0 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d2 x2 (op x0 x0)))) (e26 x0 x0 x1)) : (op (i1 x0 x0 x1) (d2 x2 (op x0 x0))) = (op (op (op x0 x0) (op x0 x0)) (d2 x2 (op x0 x0)))).trans ((e21 (op x0 x0) x2) : (op (op (op x0 x0) (op x0 x0)) (d2 x2 (op x0 x0))) = x2))
  have e63 : ∀ (x0 x1 x2 : M), (d2 (op (i1 x0 x0 x1) x2) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op h x2) (op x0 x0))) (e26 x0 x0 x1)) : (d2 (op (i1 x0 x0 x1) x2) (op x0 x0)) = (d2 (op (op (op x0 x0) (op x0 x0)) x2) (op x0 x0))).trans ((e22 (op x0 x0) x2) : (d2 (op (op (op x0 x0) (op x0 x0)) x2) (op x0 x0)) = x2))
  have e74 : ∀ (x0 x1 x3 : M), (op (i1 x0 x0 x1) (d2 x3 (op x0 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 h (op x0 x0))) (fun (h : M) => ⟨(op (i1 x0 x0 x1) h), (e63 x0 x1 h)⟩) (op (i1 x0 x0 x1) (d2 x3 (op x0 x0))) x3 (e63 x0 x1 (d2 x3 (op x0 x0)))
  obtain ⟨d3, e75⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (i1 x1 x1 x0) x0) := ⟨fun x0 x1 => (op (i1 x1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e77 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e75 x0 x1)) : (d2 (d3 x0 x1) (op x1 x1)) = (d2 (op (i1 x1 x1 x0) x0) (op x1 x1))).trans ((e63 x1 x0 x0) : (d2 (op (i1 x1 x1 x0) x0) (op x1 x1)) = x0))
  have e78 : ∀ (x0 x1 : M), (d3 (d2 x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e75 (d2 x0 (op x1 x1)) x1) : (d3 (d2 x0 (op x1 x1)) x1) = (op (i1 x1 x1 (d2 x0 (op x1 x1))) (d2 x0 (op x1 x1)))).trans ((e74 x1 (d2 x0 (op x1 x1)) x0) : (op (i1 x1 x1 (d2 x0 (op x1 x1))) (d2 x0 (op x1 x1))) = x0))
  have e84 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 (op x1 x1)) (i1 x1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d3 x0 (op x1 x1)) h)) (e26 x1 x1 x2)) : (d2 (d3 x0 (op x1 x1)) (i1 x1 x1 x2)) = (d2 (d3 x0 (op x1 x1)) (op (op x1 x1) (op x1 x1)))).trans ((e77 x0 (op x1 x1)) : (d2 (d3 x0 (op x1 x1)) (op (op x1 x1) (op x1 x1))) = x0))
  have e85 : ∀ (x0 x1 x2 : M), (op (i1 x0 x0 x1) x2) = (d3 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 x0 x1) h)) (e77 x2 x0).symm) : (op (i1 x0 x0 x1) x2) = (op (i1 x0 x0 x1) (d2 (d3 x2 x0) (op x0 x0)))).trans ((e62 x0 x1 (d3 x2 x0)) : (op (i1 x0 x0 x1) (d2 (d3 x2 x0) (op x0 x0))) = (d3 x2 x0)))
  have e88 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 (i1 x1 x1 x2)) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d2 x0 h) (op x1 x1))) (e26 x1 x1 x2)) : (d3 (d2 x0 (i1 x1 x1 x2)) (op x1 x1)) = (d3 (d2 x0 (op (op x1 x1) (op x1 x1))) (op x1 x1))).trans ((e78 x0 (op x1 x1)) : (d3 (d2 x0 (op (op x1 x1) (op x1 x1))) (op x1 x1)) = x0))
  obtain ⟨d4, e110⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 x0 (i1 x1 x1 x0)) := ⟨fun x0 x1 => (d2 x0 (i1 x1 x1 x0)), fun x0 x1 => rfl⟩
  have e112 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x1 x1))) (e110 x0 x1)) : (d3 (d4 x0 x1) (op x1 x1)) = (d3 (d2 x0 (i1 x1 x1 x0)) (op x1 x1))).trans ((e88 x0 x1 x0) : (d3 (d2 x0 (i1 x1 x1 x0)) (op x1 x1)) = x0))
  have e122 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 x1 x1 x2)) = (d4 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (i1 x1 x1 x2))) (e112 x0 x1).symm) : (d2 x0 (i1 x1 x1 x2)) = (d2 (d3 (d4 x0 x1) (op x1 x1)) (i1 x1 x1 x2))).trans ((e84 (d4 x0 x1) x1 x2) : (d2 (d3 (d4 x0 x1) (op x1 x1)) (i1 x1 x1 x2)) = (d4 x0 x1)))
  have e128 : ∀ (x0 x1 x2 : M), (d4 (op (d3 (i1 x0 x0 x1) x0) x2) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d4 (op h x2) x0)) (e85 x0 x1 (i1 x0 x0 x1)).symm) : (d4 (op (d3 (i1 x0 x0 x1) x0) x2) x0) = (d4 (op (op (i1 x0 x0 x1) (i1 x0 x0 x1)) x2) x0)).trans ((e122 (op (op (i1 x0 x0 x1) (i1 x0 x0 x1)) x2) x0 x1).symm : (d4 (op (op (i1 x0 x0 x1) (i1 x0 x0 x1)) x2) x0) = (d2 (op (op (i1 x0 x0 x1) (i1 x0 x0 x1)) x2) (i1 x0 x0 x1)))).trans ((e22 (i1 x0 x0 x1) x2) : (d2 (op (op (i1 x0 x0 x1) (i1 x0 x0 x1)) x2) (i1 x0 x0 x1)) = x2))
  obtain ⟨d6, e168⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (d3 (i1 x1 x1 x0) x1) x0) := ⟨fun x0 x1 => (op (d3 (i1 x1 x1 x0) x1) x0), fun x0 x1 => rfl⟩
  have e170 : ∀ (x0 x1 : M), (d4 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e168 x0 x1)) : (d4 (d6 x0 x1) x1) = (d4 (op (d3 (i1 x1 x1 x0) x1) x0) x1)).trans ((e128 x1 x0 x0) : (d4 (op (d3 (i1 x1 x1 x0) x1) x0) x1) = x0))
  have e352 : ∀ (x0 x1 : M), (d1 x0 x0 x0) = (op x0 (d4 x1 x0)) := fun x0 x1 => (((((e44 x0 x0 (d1 x1 x0 (i1 x0 x0 x0))) : (d1 x0 x0 x0) = (d1 x0 (d1 x1 x0 (i1 x0 x0 x0)) x0)).trans ((e58 x0 (d1 x1 x0 (i1 x0 x0 x0)) x0).symm : (d1 x0 (d1 x1 x0 (i1 x0 x0 x0)) x0) = (op x0 (op (d1 x1 x0 (i1 x0 x0 x0)) (i1 x0 x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e32 x1 x0 (i1 x0 x0 x0))) : (op x0 (op (d1 x1 x0 (i1 x0 x0 x0)) (i1 x0 x0 x0))) = (op x0 (d2 x1 (i1 x0 x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e122 x1 x0 x0)) : (op x0 (d2 x1 (i1 x0 x0 x0))) = (op x0 (d4 x1 x0))))
  have e366 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e170 x1 x0).symm) : (op x0 x1) = (op x0 (d4 (d6 x1 x0) x0))).trans ((e352 x0 (d6 x1 x0)).symm : (op x0 (d4 (d6 x1 x0) x0)) = (d1 x0 x0 x0)))
  have e373 : ∀ (x0 x1 : M), (d1 (op x0 x0) (op x0 x0) (op x0 x0)) = x1 := fun x0 x1 => (((e366 (op x0 x0) (d2 x1 x0)).symm : (d1 (op x0 x0) (op x0 x0) (op x0 x0)) = (op (op x0 x0) (d2 x1 x0))).trans ((e21 x0 x1) : (op (op x0 x0) (d2 x1 x0)) = x1))
  intro ua ub
  exact (e373 ua ua).symm.trans (e373 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x2 (op (op x1 x1) (op x1 x0)))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

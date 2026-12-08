import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 (op x2 x0))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 (op x2 x0))) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 (op c910 c900))) = (op c901 (op c910 (op c910 c901))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 (op x2 (op x2 x1))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 (op x2 (op x2 x1))) x0))) = x1)
    have s2_4 : (op c900 (op c910 (op c910 c900))) = (op c901 (op c910 (op c910 c901))) := (hyp : (op c900 (op c910 (op c910 c900))) = (op c901 (op c910 (op c910 c901))))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op c900 (op (op c900 c900) (op (op c900 (op c910 (op c910 c900))) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op (op c900 c900) (op h c900)))) s2_4) : (op c900 (op (op c900 c900) (op (op c900 (op c910 (op c910 c900))) c900))) = (op c900 (op (op c900 c900) (op (op c901 (op c910 (op c910 c901))) c900))))).trans ((s2_3 c900 c901 c910) : (op c900 (op (op c900 c900) (op (op c901 (op c910 (op c910 c901))) c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (op x1 (i1 x2 x1)))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 (op x1 x0)))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 (op x1 x0)))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 (op x1 x0))) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 (op x1 x0))) x1) x0 (e2 x1 (op x0 (op x1 (op x1 x0))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 (op x2 (op x2 x1))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 (op x2 (op x2 x1))) x0))) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 (op x1 x0))) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 (op x1 x0))) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (op x1 (i1 x2 x1)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op x1 (op x1 h))), (e6 h x1)⟩) (op (i1 x2 x1) (op x1 (op x1 (i1 x2 x1)))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op x1 (op x1 x0))) = (d1 x0 x1))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op x1 (op x1 (i1 x0 x1))))).trans ((e7 x1 x0) : (op (i1 x0 x1) (op x1 (op x1 (i1 x0 x1)))) = x0))
  have e14 : ∀ (x0 : M), (op (op x0 x0) (d1 x0 x0)) = (d1 (op x0 x0) x0) := fun x0 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e9 x0 x0).symm) : (op (op x0 x0) (d1 x0 x0)) = (op (op x0 x0) (op x0 (op x0 (op x0 x0))))).trans ((e9 (op x0 x0) x0) : (op (op x0 x0) (op x0 (op x0 (op x0 x0)))) = (d1 (op x0 x0) x0)))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (d1 x1 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op h x0)))) (e9 x1 x2).symm) : (op x0 (op (op x0 x0) (op (d1 x1 x2) x0))) = (op x0 (op (op x0 x0) (op (op x1 (op x2 (op x2 x1))) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op (op x0 x0) (op (op x1 (op x2 (op x2 x1))) x0))) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (d1 (op x0 x3) x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 x0) (op (d1 h x2) x0)), (e17 x0 h x2)⟩) (op (op x0 x0) (op (d1 (op x0 x3) x2) x0)) x3 (e17 x0 (op x0 x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x1) (op (d1 x0 x0) x1)) := ⟨fun x0 x1 => (op (op x1 x1) (op (d1 x0 x0) x1)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op x0 x0) (op (d1 x1 x1) x0)) = (d2 x1 x0) := fun x0 x1 => ((e19 x1 x0).symm : (op (op x0 x0) (op (d1 x1 x1) x0)) = (d2 x1 x0))
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x0 x0) (op (d1 x1 x1) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op (op x0 x0) (op (d1 x1 x1) x0))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op x0 x0) (op (d1 (op x0 x1) (op x0 x1)) x0))).trans ((e18 x0 (op x0 x1) x1) : (op (op x0 x0) (op (d1 (op x0 x1) (op x0 x1)) x0)) = x1))
  have e26 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op (op x0 x0) (op x3 x0))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) (op h x0)))) (fun (h : M) => ⟨(d1 h x2), (e17 x0 h x2)⟩) (d1 (op x0 (op (op x0 x0) (op x3 x0))) x2) x3 (e17 x0 (op x0 (op (op x0 x0) (op x3 x0))) x2)
  have e27 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op (op x0 x0) (op x1 x0))) x2) = x1 := fun x0 x1 x2 => ((e26 x0 x2 x1) : (d1 (op x0 (op (op x0 x0) (op x1 x0))) x2) = x1)
  have e35 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 (d1 x1 x0) x1) := fun x0 x1 => (((e22 x1 (op x0 (op x0 x1))).symm : (op x0 (op x0 x1)) = (d2 (op x1 (op x0 (op x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e9 x1 x0)) : (d2 (op x1 (op x0 (op x0 x1))) x1) = (d2 (d1 x1 x0) x1)))
  have e67 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e17 x0 x0 x2).symm) : (d1 x0 x1) = (d1 (op x0 (op (op x0 x0) (op (d1 x0 x2) x0))) x1)).trans ((e27 x0 (d1 x0 x2) x1) : (d1 (op x0 (op (op x0 x0) (op (d1 x0 x2) x0))) x1) = (d1 x0 x2)))
  have e71 : ∀ (x0 x1 : M), (d1 x0 x0) = (d1 x0 x1) := fun x0 x1 => ((((e27 x0 (d1 x0 x0) x1).symm : (d1 x0 x0) = (d1 (op x0 (op (op x0 x0) (op (d1 x0 x0) x0))) x1)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x1)) (e20 x0 x0)) : (d1 (op x0 (op (op x0 x0) (op (d1 x0 x0) x0))) x1) = (d1 (op x0 (d2 x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e21 x0 x0)) : (d1 (op x0 (d2 x0 x0)) x1) = (d1 x0 x1)))
  have e79 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e67 (i1 x0 x1) x1 x2).symm : (d1 (i1 x0 x1) x2) = (d1 (i1 x0 x1) x1)).trans ((e11 x0 x1) : (d1 (i1 x0 x1) x1) = x0))
  have e91 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x1) x0) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e35 x1 x0).symm) : (d2 (d2 (d1 x0 x1) x0) x1) = (d2 (op x1 (op x1 x0)) x1)).trans ((e22 x1 (op x1 x0)) : (d2 (op x1 (op x1 x0)) x1) = (op x1 x0)))
  have e98 : ∀ (x0 x1 : M), (d1 (d1 x0 x0) x1) = (op x0 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (d1 h x1)) (e21 x0 (d1 x0 x0)).symm) : (d1 (d1 x0 x0) x1) = (d1 (op x0 (d2 (d1 x0 x0) x0)) x1)).trans ((congrArg (fun (h : M) => (d1 (op x0 (d2 h x0)) x1)) (e71 x0 (op x0 x0))) : (d1 (op x0 (d2 (d1 x0 x0) x0)) x1) = (d1 (op x0 (d2 (d1 x0 (op x0 x0)) x0)) x1))).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x1)) (e35 (op x0 x0) x0).symm) : (d1 (op x0 (d2 (d1 x0 (op x0 x0)) x0)) x1) = (d1 (op x0 (op (op x0 x0) (op (op x0 x0) x0))) x1))).trans ((e27 x0 (op x0 x0) x1) : (d1 (op x0 (op (op x0 x0) (op (op x0 x0) x0))) x1) = (op x0 x0)))
  have e100 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 (d1 x1 x2) x1) := fun x0 x1 x2 => (((e35 x0 x1) : (op x0 (op x0 x1)) = (d2 (d1 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e67 x1 x0 x2)) : (d2 (d1 x1 x0) x1) = (d2 (d1 x1 x2) x1)))
  have e107 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (d1 x0 x1) x2) := fun x0 x1 x2 => (((e98 x0 x2).symm : (op x0 x0) = (d1 (d1 x0 x0) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e67 x0 x0 x1)) : (d1 (d1 x0 x0) x2) = (d1 (d1 x0 x1) x2)))
  have e109 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (op (i1 x0 x2) (i1 x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e79 x0 x2 (i1 x0 x2)).symm) : (d1 x0 x1) = (d1 (d1 (i1 x0 x2) (i1 x0 x2)) x1)).trans ((e98 (i1 x0 x2) x1) : (d1 (d1 (i1 x0 x2) (i1 x0 x2)) x1) = (op (i1 x0 x2) (i1 x0 x2))))
  have e240 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x0 x1)) x2) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e100 x0 x1 x2)) : (d2 (op x0 (op x0 x1)) x2) = (d2 (d2 (d1 x1 x2) x1) x2)).trans ((e91 x1 x2) : (d2 (d2 (d1 x1 x2) x1) x2) = (op x2 x1)))
  have e269 : ∀ (x0 x1 : M), (op (i1 x0 x1) (i1 x0 x1)) = (d1 x0 x0) := fun x0 x1 => (((e109 x0 x0 x1).symm : (op (i1 x0 x1) (i1 x0 x1)) = (d1 x0 x0)).trans ((e71 x0 x0).symm : (d1 x0 x0) = (d1 x0 x0)))
  have e385 : ∀ (x0 : M), (op (d1 x0 x0) x0) = (op x0 x0) := fun x0 => ((((((congrArg (fun (h : M) => (op (d1 x0 x0) h)) (e79 x0 x0 (i1 x0 x0)).symm) : (op (d1 x0 x0) x0) = (op (d1 x0 x0) (d1 (i1 x0 x0) (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (op h (d1 (i1 x0 x0) (i1 x0 x0)))) (e269 x0 x0).symm) : (op (d1 x0 x0) (d1 (i1 x0 x0) (i1 x0 x0))) = (op (op (i1 x0 x0) (i1 x0 x0)) (d1 (i1 x0 x0) (i1 x0 x0))))).trans ((e14 (i1 x0 x0)) : (op (op (i1 x0 x0) (i1 x0 x0)) (d1 (i1 x0 x0) (i1 x0 x0))) = (d1 (op (i1 x0 x0) (i1 x0 x0)) (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 x0))) (e269 x0 x0)) : (d1 (op (i1 x0 x0) (i1 x0 x0)) (i1 x0 x0)) = (d1 (d1 x0 x0) (i1 x0 x0)))).trans ((e98 x0 (i1 x0 x0)) : (d1 (d1 x0 x0) (i1 x0 x0)) = (op x0 x0)))
  have e404 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => ((((e27 x0 (d1 x0 x0) x0).symm : (d1 x0 x0) = (d1 (op x0 (op (op x0 x0) (op (d1 x0 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 (op (op x0 x0) h)) x0)) (e385 x0)) : (d1 (op x0 (op (op x0 x0) (op (d1 x0 x0) x0))) x0) = (d1 (op x0 (op (op x0 x0) (op x0 x0))) x0))).trans ((e27 x0 x0 x0) : (d1 (op x0 (op (op x0 x0) (op x0 x0))) x0) = x0))
  have e417 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (op x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op h x0)))) (e404 x1).symm) : (op x0 (op (op x0 x0) (op x1 x0))) = (op x0 (op (op x0 x0) (op (d1 x1 x1) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op (op x0 x0) (op (d1 x1 x1) x0))) = x1))
  have e420 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e67 x0 x0 x1).symm : (d1 x0 x1) = (d1 x0 x0)).trans ((e404 x0) : (d1 x0 x0) = x0))
  have e422 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x0 x1) := fun x0 x1 => (((e107 x0 x1 (d1 x0 x1)) : (op x0 x0) = (d1 (d1 x0 x1) (d1 x0 x1))).trans ((e404 (d1 x0 x1)) : (d1 (d1 x0 x1) (d1 x0 x1)) = (d1 x0 x1)))
  have e436 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((e422 x0 x0) : (op x0 x0) = (d1 x0 x0)).trans ((e420 x0 x0) : (d1 x0 x0) = x0))
  have e437 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e436 x0).symm) : (d2 x0 x0) = (d2 (op x0 x0) x0)).trans ((e22 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e439 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1 x0) := fun x0 x1 => ((((e240 x1 x1 x0).symm : (op x0 x1) = (d2 (op x1 (op x1 x1)) x0)).trans ((congrArg (fun (h : M) => (d2 (op x1 h) x0)) (e436 x1)) : (d2 (op x1 (op x1 x1)) x0) = (d2 (op x1 x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e436 x1)) : (d2 (op x1 x1) x0) = (d2 x1 x0)))
  have e442 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e439 x1 (d2 x0 x1)).symm : (d2 (d2 x0 x1) x1) = (op x1 (d2 x0 x1))).trans ((e21 x1 x0) : (op x1 (d2 x0 x1)) = x0))
  have e444 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => ((((((((e442 (d2 x0 x1) x0).symm : (d2 x0 x1) = (d2 (d2 (d2 x0 x1) x0) x0)).trans ((e439 x0 (d2 (d2 x0 x1) x0)).symm : (d2 (d2 (d2 x0 x1) x0) x0) = (op x0 (d2 (d2 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e439 x0 (d2 x0 x1)).symm) : (op x0 (d2 (d2 x0 x1) x0)) = (op x0 (op x0 (d2 x0 x1))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e439 x1 x0).symm) : (op x0 (op x0 (d2 x0 x1))) = (op x0 (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x1 x0)))) (e437 x0).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op (d2 x0 x0) (op x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x1 x0)))) (e439 x0 x0).symm) : (op x0 (op (d2 x0 x0) (op x1 x0))) = (op x0 (op (op x0 x0) (op x1 x0))))).trans ((e417 x0 x1) : (op x0 (op (op x0 x0) (op x1 x0))) = x1))
  have e445 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e444 x0 x0).symm : x0 = (d2 x0 x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e444 x1 x0).symm) : (d2 x0 x0) = (d2 (d2 x1 x0) x0))).trans ((e442 x1 x0) : (d2 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e445 ua ua).symm.trans (e445 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 (op x2 x0))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

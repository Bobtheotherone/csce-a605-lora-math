import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) (op x0 x0)) = x2)
    have s2_4 : (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901) := (hyp : (op (op c910 (op c910 c911)) c900) = (op (op c910 (op c910 c911)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 (op c910 c911)) c900) c910) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op h c910) c910) (op c910 c910))) s2_4) : (op (op (op (op (op c910 (op c910 c911)) c900) c910) c910) (op c910 c910)) = (op (op (op (op (op c910 (op c910 c911)) c901) c910) c910) (op c910 c910)))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 (op c910 c911)) c901) c910) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x1 x2)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x1 x2)) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x1 x2)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) (op x0 x0)) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x0 x1)) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 (op x0 x1)) x2) x0 x1) = x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op x0 (op x0 x1)) x2) = (d1 x2 x0 x1))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op x1 x2)) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op x1 (op x1 x2)) x0) x1 x2) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) (op x1 x1))) (e11 x1 x2 x0).symm) : (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) (op x1 x1))).trans ((e4 x1 x2 x0) : (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) (op x1 x1)) = x0))
  have e19 : ∀ (x1 x2 x3 : M), (op (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (op (d1 h x1 x2) x1) x1), (e18 h x1 x2)⟩) (op (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x1) x3 (e18 (op x3 (op x1 x1)) x1 x2)
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e20 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (d1 x0 x1 x0) x1) x1) (op x1 x1))).trans ((e18 x0 x1 x0) : (op (op (op (d1 x0 x1 x0) x1) x1) (op x1 x1)) = x0))
  have e23 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e20 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1) x1)).trans ((e19 x1 (op x0 (op x1 x1)) x0) : (op (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1) x1) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (d1 (op x0 (op x1 x1)) x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((e19 x1 x2 x0) : (op (op (d1 (op x0 (op x1 x1)) x1 x2) x1) x1) = x0)
  have e40 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 (d1 (op x2 x2) x0 x1) x2) := fun x0 x1 x2 => (((e23 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) (op x2 x2)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e11 x0 x1 (op x2 x2))) : (d2 (op (op x0 (op x0 x1)) (op x2 x2)) x2) = (d2 (d1 (op x2 x2) x0 x1) x2)))
  obtain ⟨d4, e50⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e51 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e50 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d4 x0 x1))
  have e70 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) (op x1 x1)) = (op x0 (d4 x1 x1)) := fun x0 x1 => ((((e51 (d2 x0 x1) (op x1 x1)).symm : (d4 (d2 x0 x1) (op x1 x1)) = (op (op (d2 x0 x1) (op x1 x1)) (op (op x1 x1) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op h (op (op x1 x1) (op x1 x1)))) (e22 x0 x1)) : (op (op (d2 x0 x1) (op x1 x1)) (op (op x1 x1) (op x1 x1))) = (op x0 (op (op x1 x1) (op x1 x1))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e51 x1 x1)) : (op x0 (op (op x1 x1) (op x1 x1))) = (op x0 (d4 x1 x1))))
  have e86 : ∀ (x1 x2 x3 : M), (op (op (op (d1 x3 x1 x2) x1) x1) (op x1 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op (d1 h x1 x2) x1) x1)) (fun (h : M) => ⟨(op h (op x1 x1)), (e24 h x1 x2)⟩) (op (op (op (d1 x3 x1 x2) x1) x1) (op x1 x1)) x3 (e24 (op (op (d1 x3 x1 x2) x1) x1) x1 x2)
  have e87 : ∀ (x0 x1 x2 : M), (d4 (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((e51 (op (d1 x0 x1 x2) x1) x1).symm : (d4 (op (d1 x0 x1 x2) x1) x1) = (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1))).trans ((e86 x1 x2 x0) : (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = x0))
  have e98 : ∀ (x1 x2 x3 : M), (op (d1 (d4 x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d4 h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e87 h x1 x2)⟩) (op (d1 (d4 x3 x1) x1 x2) x1) x3 (e87 (d4 x3 x1) x1 x2)
  obtain ⟨d5, e99⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e102 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e99 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op (d1 (d4 x0 x1) x1 (d4 x0 x1)) x1)).trans ((e98 x1 (d4 x0 x1) x0) : (op (d1 (d4 x0 x1) x1 (d4 x0 x1)) x1) = x0))
  have e104 : ∀ (x1 x2 x3 : M), (d1 (d4 (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d4 (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e87 h x1 x2)⟩) (d1 (d4 (op x3 x1) x1) x1 x2) x3 (e87 (d4 (op x3 x1) x1) x1 x2)
  have e105 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e104 x1 x2 x0) : (d1 (d4 (op x0 x1) x1) x1 x2) = x0)
  have e110 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d5 x0 x1) := fun x0 x1 x2 => (((e102 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d5 (d4 (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e87 x0 x1 x2)) : (d5 (d4 (op (d1 x0 x1 x2) x1) x1) x1) = (d5 x0 x1)))
  have e121 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e87 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (d4 (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e105 (d1 x0 x1 x3) x1 x2) : (d1 (d4 (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e129 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e121 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e12 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e184 : ∀ (x0 x1 : M), (d2 (d2 (d1 (op x0 x0) x1 x1) x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e40 x1 x1 x0).symm) : (d2 (d2 (d1 (op x0 x0) x1 x1) x0) x1) = (d2 (op x1 (op x1 x1)) x1)).trans ((e23 x1 x1) : (d2 (op x1 (op x1 x1)) x1) = x1))
  have e203 : ∀ (x0 x1 x2 : M), (d2 (d2 (d1 (op x0 x0) x1 x2) x0) x1) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d2 h x0) x1)) (e121 (op x0 x0) x1 x1 x2).symm) : (d2 (d2 (d1 (op x0 x0) x1 x2) x0) x1) = (d2 (d2 (d1 (op x0 x0) x1 x1) x0) x1)).trans ((e184 x0 x1) : (d2 (d2 (d1 (op x0 x0) x1 x1) x0) x1) = x1))
  have e217 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e40 x0 x1 x0)) : (d2 (op x0 (op x0 x1)) x0) = (d2 (d2 (d1 (op x0 x0) x0 x1) x0) x0)).trans ((e203 x0 x0 x1) : (d2 (d2 (d1 (op x0 x0) x0 x1) x0) x0) = x0))
  have e220 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = (op x0 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (e217 x0 x1).symm) : (op x0 (op x0 x0)) = (op (d2 (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((e22 (op x0 (op x0 x1)) x0) : (op (d2 (op x0 (op x0 x1)) x0) (op x0 x0)) = (op x0 (op x0 x1))))
  have e227 : ∀ (x0 x1 : M), (d1 (d4 x0 x0) x0 x1) = (d4 x0 (op x0 x0)) := fun x0 x1 => ((((e11 x0 x1 (d4 x0 x0)).symm : (d1 (d4 x0 x0) x0 x1) = (op (op x0 (op x0 x1)) (d4 x0 x0))).trans ((e70 (op x0 (op x0 x1)) x0).symm : (op (op x0 (op x0 x1)) (d4 x0 x0)) = (d4 (d2 (op x0 (op x0 x1)) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d4 h (op x0 x0))) (e217 x0 x1)) : (d4 (d2 (op x0 (op x0 x1)) x0) (op x0 x0)) = (d4 x0 (op x0 x0))))
  have e262 : ∀ (x0 : M), (op (d4 x0 (op x0 x0)) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op h x0)) (e227 x0 x0).symm) : (op (d4 x0 (op x0 x0)) x0) = (op (d1 (d4 x0 x0) x0 x0) x0)).trans ((e110 (d4 x0 x0) x0 x0) : (op (d1 (d4 x0 x0) x0 x0) x0) = (d5 (d4 x0 x0) x0))).trans ((e102 x0 x0) : (d5 (d4 x0 x0) x0) = x0))
  have e264 : ∀ (x0 x1 : M), (d1 x0 (d4 x1 (op x1 x1)) x1) = (op x1 x0) := fun x0 x1 => ((((e11 (d4 x1 (op x1 x1)) x1 x0).symm : (d1 x0 (d4 x1 (op x1 x1)) x1) = (op (op (d4 x1 (op x1 x1)) (op (d4 x1 (op x1 x1)) x1)) x0)).trans ((congrArg (fun (h : M) => (op (op (d4 x1 (op x1 x1)) h) x0)) (e262 x1)) : (op (op (d4 x1 (op x1 x1)) (op (d4 x1 (op x1 x1)) x1)) x0) = (op (op (d4 x1 (op x1 x1)) x1) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e262 x1)) : (op (op (d4 x1 (op x1 x1)) x1) x0) = (op x1 x0)))
  have e280 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (d4 x0 (op x0 x0)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d4 x0 (op x0 x0)) x2)) (e264 x1 x0).symm) : (i1 (op x0 x1) (d4 x0 (op x0 x0)) x2) = (i1 (d1 x1 (d4 x0 (op x0 x0)) x0) (d4 x0 (op x0 x0)) x2)).trans ((e129 x1 (d4 x0 (op x0 x0)) x0 x2) : (i1 (d1 x1 (d4 x0 (op x0 x0)) x0) (d4 x0 (op x0 x0)) x2) = x1))
  have e310 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e280 x0 (op x0 x0) x0).symm : (op x0 x0) = (i1 (op x0 (op x0 x0)) (d4 x0 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i1 h (d4 x0 (op x0 x0)) x0)) (e220 x0 x1)) : (i1 (op x0 (op x0 x0)) (d4 x0 (op x0 x0)) x0) = (i1 (op x0 (op x0 x1)) (d4 x0 (op x0 x0)) x0))).trans ((e280 x0 (op x0 x1) x0) : (i1 (op x0 (op x0 x1)) (d4 x0 (op x0 x0)) x0) = (op x0 x1)))
  have e347 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e280 x1 x0 x0).symm : x0 = (i1 (op x1 x0) (d4 x1 (op x1 x1)) x0)).trans ((congrArg (fun (h : M) => (i1 h (d4 x1 (op x1 x1)) x0)) (e310 x1 x0).symm) : (i1 (op x1 x0) (d4 x1 (op x1 x1)) x0) = (i1 (op x1 x1) (d4 x1 (op x1 x1)) x0))).trans ((e280 x1 x1 x0) : (i1 (op x1 x1) (d4 x1 (op x1 x1)) x0) = x1))
  intro ua ub
  exact (e347 ua ua).symm.trans (e347 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x0) x1) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

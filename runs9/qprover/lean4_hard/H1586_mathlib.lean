import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) (op (op x0 x1) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x0) x2)) x0) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c910) c910) (op (op c900 c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) c910) c910) h) c910)) s2_4) : (op (op (op (op (op c910 c900) c910) c910) (op (op c900 c910) c900)) c910) = (op (op (op (op (op c910 c900) c910) c910) (op (op c901 c910) c901)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 c900) c910) c910) (op (op c901 c910) c901)) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x0) x2)) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e13 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) x0) x0) (op (op (op x3 x0) x0) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) x0) (op (op h x0) h)), (e6 x0 x1 h)⟩) (op (op (op (op x0 x1) x0) x0) (op (op (op x3 x0) x0) (op x3 x0))) x3 (e6 x0 x1 (op x3 x0))
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) x1) x1) (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) x1) (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x0) x0) (op (op x1 x0) x1)) = (d1 x1 x0) := fun x0 x1 => ((e14 x1 x0).symm : (op (op (op (op x0 x1) x0) x0) (op (op x1 x0) x1)) = (d1 x1 x0))
  have e16 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e14 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) x1) x1) (op (op x0 x1) x0)) x1)).trans ((e6 x1 x0 x0) : (op (op (op (op (op x1 x0) x1) x1) (op (op x0 x1) x0)) x1) = x0))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e14 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) x1) x1) (op (op (op x0 x1) x1) (op x0 x1)))).trans ((e13 x1 (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) x1) x1) (op (op (op x0 x1) x1) (op x0 x1))) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x0) (op (op (op x2 x0) x0) (op x2 x0))) = x2 := fun x0 x1 x2 => ((e13 x0 x1 x2) : (op (op (op (op x0 x1) x0) x0) (op (op (op x2 x0) x0) (op x2 x0))) = x2)
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x0) x0) h) x0)) (e7 x2 x0).symm) : (op (op (op (op (op x0 x1) x0) x0) x2) x0) = (op (op (op (op (op x0 x1) x0) x0) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0)).trans ((e6 x0 x1 (i1 x2 x0)) : (op (op (op (op (op x0 x1) x0) x0) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0) = (i1 x2 x0)))
  have e32 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = (d1 x0 (i1 x0 x1)) := fun x0 x1 => (((e17 (op (i1 x0 x1) x1) (i1 x0 x1)).symm : (op (i1 x0 x1) x1) = (d1 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e7 x0 x1)) : (d1 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1)) = (d1 x0 (i1 x0 x1))))
  have e34 : ∀ (x0 : M), (op (op x0 x0) x0) = (i1 (d1 x0 x0) x0) := fun x0 => (((e8 (op (op x0 x0) x0) x0).symm : (op (op x0 x0) x0) = (i1 (op (op (op (op x0 x0) x0) x0) (op (op x0 x0) x0)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e15 x0 x0)) : (i1 (op (op (op (op x0 x0) x0) x0) (op (op x0 x0) x0)) x0) = (i1 (d1 x0 x0) x0)))
  have e48 : ∀ (x0 x1 : M), (d1 (d1 x0 (i1 x0 x1)) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e32 x0 x1).symm) : (d1 (d1 x0 (i1 x0 x1)) x1) = (d1 (op (i1 x0 x1) x1) x1)).trans ((e17 (i1 x0 x1) x1) : (d1 (op (i1 x0 x1) x1) x1) = (i1 x0 x1)))
  have e69 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x0) x0) (d1 x0 x0)) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) x0) h)) (e15 x0 x0).symm) : (op (op (op (op x0 x1) x0) x0) (d1 x0 x0)) = (op (op (op (op x0 x1) x0) x0) (op (op (op (op x0 x0) x0) x0) (op (op x0 x0) x0)))).trans ((e18 x0 x1 (op x0 x0)) : (op (op (op (op x0 x1) x0) x0) (op (op (op (op x0 x0) x0) x0) (op (op x0 x0) x0))) = (op x0 x0)))
  have e80 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x0) x2) = (d1 (i1 x2 x0) x0) := fun x0 x1 x2 => (((e17 (op (op (op (op x0 x1) x0) x0) x2) x0).symm : (op (op (op (op x0 x1) x0) x0) x2) = (d1 (op (op (op (op (op x0 x1) x0) x0) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e24 x0 x1 x2)) : (d1 (op (op (op (op (op x0 x1) x0) x0) x2) x0) x0) = (d1 (i1 x2 x0) x0)))
  have e93 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d1 (op x0 x0) (d1 x0 x0)) := fun x0 x1 => (((e17 (op (op (op x0 x1) x0) x0) (d1 x0 x0)).symm : (op (op (op x0 x1) x0) x0) = (d1 (op (op (op (op x0 x1) x0) x0) (d1 x0 x0)) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 x0 x0))) (e69 x0 x1)) : (d1 (op (op (op (op x0 x1) x0) x0) (d1 x0 x0)) (d1 x0 x0)) = (d1 (op x0 x0) (d1 x0 x0))))
  have e112 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d1 (op x0 x0) (d1 x0 x0)) x0) := fun x0 x1 => (((e17 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e93 x0 x1)) : (d1 (op (op (op x0 x1) x0) x0) x0) = (d1 (d1 (op x0 x0) (d1 x0 x0)) x0)))
  have e150 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (op (op x0 x2) x0) := fun x0 x1 x2 => ((((e17 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e93 x0 x1)) : (d1 (op (op (op x0 x1) x0) x0) x0) = (d1 (d1 (op x0 x0) (d1 x0 x0)) x0))).trans ((e112 x0 x2).symm : (d1 (d1 (op x0 x0) (d1 x0 x0)) x0) = (op (op x0 x2) x0)))
  have e152 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x0) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2)) (e150 x0 x2 x1).symm) : (i1 (op (op x0 x1) x0) x2) = (i1 (op (op x0 x2) x0) x2)).trans ((e8 x0 x2) : (i1 (op (op x0 x2) x0) x2) = x0))
  have e157 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e17 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e150 x0 x2 x1).symm) : (d1 (op (op x0 x1) x0) x0) = (d1 (op (op x0 x2) x0) x0))).trans ((e17 (op x0 x2) x0) : (d1 (op (op x0 x2) x0) x0) = (op x0 x2)))
  have e172 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e157 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e16 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e193 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e172 x0 x2 x1).symm) : (d1 x0 x1) = (d1 (op (d1 x0 x2) x1) x1)).trans ((e17 (d1 x0 x2) x1) : (d1 (op (d1 x0 x2) x1) x1) = (d1 x0 x2)))
  have e197 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = (op x1 x1) := fun x0 x1 => ((((e80 x1 x0 x0).symm : (d1 (i1 x0 x1) x1) = (op (op (op (op x1 x0) x1) x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e93 x1 x0)) : (op (op (op (op x1 x0) x1) x1) x0) = (op (d1 (op x1 x1) (d1 x1 x1)) x0))).trans ((e172 (op x1 x1) (d1 x1 x1) x0) : (op (d1 (op x1 x1) (d1 x1 x1)) x0) = (op x1 x1)))
  have e218 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x2) x1) (i1 x3 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op (op h x1) h), (e152 h x1 x2)⟩) (op (op (i1 x3 x2) x1) (i1 x3 x2)) x3 (e152 (i1 x3 x2) x1 x2)
  obtain ⟨d2, e219⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e220 : ∀ (x0 : M), (i1 (d1 x0 x0) x0) = (d2 x0) := fun x0 => (((e34 x0).symm : (i1 (d1 x0 x0) x0) = (op (op x0 x0) x0)).trans ((e219 x0).symm : (op (op x0 x0) x0) = (d2 x0)))
  have e221 : ∀ (x0 x1 : M), (i1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e219 x0)) : (i1 (d2 x0) x1) = (i1 (op (op x0 x0) x0) x1)).trans ((e152 x0 x0 x1) : (i1 (op (op x0 x0) x0) x1) = x0))
  have e222 : ∀ (x0 x1 : M), (d2 (i1 x0 x1)) = x0 := fun x0 x1 => (((e219 (i1 x0 x1)) : (d2 (i1 x0 x1)) = (op (op (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e218 (i1 x0 x1) x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x0))
  have e238 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0) x0) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 (d1 (d2 x0) h) x1)) (e221 x0 x1).symm) : (d1 (d1 (d2 x0) x0) x1) = (d1 (d1 (d2 x0) (i1 (d2 x0) x1)) x1)).trans ((e48 (d2 x0) x1) : (d1 (d1 (d2 x0) (i1 (d2 x0) x1)) x1) = (i1 (d2 x0) x1))).trans ((e221 x0 x1) : (i1 (d2 x0) x1) = x0))
  have e249 : ∀ (x0 : M), (d1 x0 x0) = (d2 (d2 x0)) := fun x0 => (((e222 (d1 x0 x0) x0).symm : (d1 x0 x0) = (d2 (i1 (d1 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h)) (e220 x0)) : (d2 (i1 (d1 x0 x0) x0)) = (d2 (d2 x0))))
  have e258 : ∀ (x0 x1 : M), (op (d2 (d2 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e249 x0).symm) : (op (d2 (d2 x0)) x1) = (op (d1 x0 x0) x1)).trans ((e172 x0 x0 x1) : (op (d1 x0 x0) x1) = x0))
  have e260 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 (d2 x0)) := fun x0 x1 => (((e193 x0 x0 x1).symm : (d1 x0 x1) = (d1 x0 x0)).trans ((e249 x0) : (d1 x0 x0) = (d2 (d2 x0))))
  have e283 : ∀ (x0 : M), (d2 (d2 (d2 (d2 (d2 x0))))) = x0 := fun x0 => ((((e260 (d2 (d2 (d2 x0))) x0).symm : (d2 (d2 (d2 (d2 (d2 x0))))) = (d1 (d2 (d2 (d2 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e260 (d2 x0) x0).symm) : (d1 (d2 (d2 (d2 x0))) x0) = (d1 (d1 (d2 x0) x0) x0))).trans ((e238 x0 x0) : (d1 (d1 (d2 x0) x0) x0) = x0))
  obtain ⟨d3, e285⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d2 (d2 (d2 x0)))) := ⟨fun x0 => (d2 (d2 (d2 (d2 x0)))), fun x0 => rfl⟩
  have e287 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e285 x0)) : (d2 (d3 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e283 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e293 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e287 x0).symm) : (i1 x0 x1) = (i1 (d2 (d3 x0)) x1)).trans ((e221 (d3 x0) x1) : (i1 (d2 (d3 x0)) x1) = (d3 x0)))
  have e294 : ∀ (x0 x1 : M), (op (d2 x0) x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h) x1)) (e287 x0).symm) : (op (d2 x0) x1) = (op (d2 (d2 (d3 x0))) x1)).trans ((e258 (d3 x0) x1) : (op (d2 (d2 (d3 x0))) x1) = (d3 x0)))
  have e305 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d3 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e287 x0).symm) : (op x0 x1) = (op (d2 (d3 x0)) x1)).trans ((e294 (d3 x0) x1) : (op (d2 (d3 x0)) x1) = (d3 (d3 x0))))
  have e309 : ∀ (x0 x1 : M), (d2 x0) = (d3 (d3 x1)) := fun x0 x1 => ((((((congrArg (fun (h : M) => (d2 h)) (e287 x0).symm) : (d2 x0) = (d2 (d2 (d3 x0)))).trans ((e260 (d3 x0) x1).symm : (d2 (d2 (d3 x0))) = (d1 (d3 x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e293 x0 x1).symm) : (d1 (d3 x0) x1) = (d1 (i1 x0 x1) x1))).trans ((e197 x0 x1) : (d1 (i1 x0 x1) x1) = (op x1 x1))).trans ((e305 x1 x1) : (op x1 x1) = (d3 (d3 x1))))
  have e310 : ∀ (x0 x1 : M), (d3 (d3 x0)) = x1 := fun x0 x1 => (((e309 (d3 x1) x0).symm : (d3 (d3 x0)) = (d2 (d3 x1))).trans ((e287 x1) : (d2 (d3 x1)) = x1))
  intro ua ub
  exact (e310 ua ua).symm.trans (e310 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 (op x0 x1)) x0)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 (op x0 x1)) x0)) (op (op x2 x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op c910 (op c900 c910)) c900)) = (op c901 (op (op c910 (op c901 c910)) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 (op x1 x0)) x1)) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 (op x1 x0)) x1)) (op (op x2 x0) x0))) = x1)
    have s2_4 : (op c900 (op (op c910 (op c900 c910)) c900)) = (op c901 (op (op c910 (op c901 c910)) c901)) := (hyp : (op c900 (op (op c910 (op c900 c910)) c900)) = (op c901 (op (op c910 (op c901 c910)) c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op (op c910 (op c900 c910)) c900)) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) c910)))) s2_4) : (op c910 (op (op c900 (op (op c910 (op c900 c910)) c900)) (op (op c900 c910) c910))) = (op c910 (op (op c901 (op (op c910 (op c901 c910)) c901)) (op (op c900 c910) c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op (op c910 (op c901 c910)) c901)) (op (op c900 c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 (op (i1 x2 x1) x1)) (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 (op x0 x1)) x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 (op x0 x1)) x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x1 (op x0 x1)) x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op (op x1 (op x0 x1)) x0)) x1) x0 (e2 x1 (op x0 (op (op x1 (op x0 x1)) x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 (op x1 x0)) x1)) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 (op x1 x0)) x1)) (op (op x2 x0) x0))) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x1 (op x0 x1)) x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op (op x1 (op x0 x1)) x0)) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 (op (i1 x2 x1) x1)) (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op (op x1 (op h x1)) h)), (e6 h x1)⟩) (op (i1 x2 x1) (op (op x1 (op (i1 x2 x1) x1)) (i1 x2 x1))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 (op x0 x1)) x0)) := ⟨fun x0 x1 => (op x0 (op (op x1 (op x0 x1)) x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op x1 (op x0 x1)) x0)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op x1 (op x0 x1)) x0)) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op x0 (op (op x1 (op x0 x1)) x0)) x1)).trans ((e6 x0 x1) : (i1 (op x0 (op (op x1 (op x0 x1)) x0)) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (op x1 (op (i1 x0 x1) x1)) (i1 x0 x1)))).trans ((e7 x1 x0) : (op (i1 x0 x1) (op (op x1 (op (i1 x0 x1) x1)) (i1 x0 x1))) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (e9 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 (op (op x0 (op x1 x0)) x1)) (op (op x2 x0) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op (op x1 (op (op x0 (op x1 x0)) x1)) (op (op x2 x0) x0))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op (op x2 x0) x0)), (e16 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) x3 (e16 x0 (op x0 x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op (op x0 x1) x1)) = (d2 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (d1 x0 x1) (op (op x0 x1) x1)) = (d2 x0 x1))
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op (op x1 x0) x0)))).trans ((e16 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op (op x1 x0) x0))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0))).trans ((e17 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0)) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1)
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x0) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (e11 x1 x0).symm) : (op x0 (op x1 (op (op x2 x0) x0))) = (op x0 (op (d1 (i1 x1 x0) x0) (op (op x2 x0) x0)))).trans ((e16 x0 (i1 x1 x0) x2) : (op x0 (op (d1 (i1 x1 x0) x0) (op (op x2 x0) x0))) = (i1 x1 x0)))
  have e33 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x1) = (d2 (d1 x1 x0) x1) := fun x0 x1 => (((e21 x1 (op (op x0 (op x1 x0)) x1)).symm : (op (op x0 (op x1 x0)) x1) = (d2 (op x1 (op (op x0 (op x1 x0)) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e9 x1 x0)) : (d2 (op x1 (op (op x0 (op x1 x0)) x1)) x1) = (d2 (d1 x1 x0) x1)))
  have e41 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1)) = (op (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1))) (e19 x0 x1).symm) : (d2 (d2 x0 x1) (d1 x0 x1)) = (d2 (op (d1 x0 x1) (op (op x0 x1) x1)) (d1 x0 x1))).trans ((e21 (d1 x0 x1) (op (op x0 x1) x1)) : (d2 (op (d1 x0 x1) (op (op x0 x1) x1)) (d1 x0 x1)) = (op (op x0 x1) x1)))
  have e51 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d2 x2 (d1 (op x1 x2) x1)) := fun x0 x1 x2 => (((e21 (d1 (op x1 x2) x1) (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x2) x1))) (e22 x1 x2 x0)) : (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1)) = (d2 x2 (d1 (op x1 x2) x1))))
  have e68 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d2 (i1 x0 x2) x2) := fun x0 x1 x2 => (((e21 x2 (op x0 (op (op x1 x2) x2))).symm : (op x0 (op (op x1 x2) x2)) = (d2 (op x2 (op x0 (op (op x1 x2) x2))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e25 x2 x0 x1)) : (d2 (op x2 (op x0 (op (op x1 x2) x2))) x2) = (d2 (i1 x0 x2) x2)))
  have e81 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op (d2 (d1 x0 x2) x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 (op x0 x1) x0) (op h x0))) (e33 x2 x0).symm) : (op (d1 (op x0 x1) x0) (op (d2 (d1 x0 x2) x0) x0)) = (op (d1 (op x0 x1) x0) (op (op (op x2 (op x0 x2)) x0) x0))).trans ((e22 x0 x1 (op x2 (op x0 x2))) : (op (d1 (op x0 x1) x0) (op (op (op x2 (op x0 x2)) x0) x0)) = x1))
  have e97 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => ((((e41 x0 x1).symm : (op (op x0 x1) x1) = (d2 (d2 x0 x1) (d1 x0 x1))).trans ((congrArg (fun (h : M) => (d2 (d2 x0 x1) (d1 h x1))) (e20 x1 x0).symm) : (d2 (d2 x0 x1) (d1 x0 x1)) = (d2 (d2 x0 x1) (d1 (op x1 (d2 x0 x1)) x1)))).trans ((e51 x2 x1 (d2 x0 x1)).symm : (d2 (d2 x0 x1) (d1 (op x1 (d2 x0 x1)) x1)) = (op (op x2 x1) x1)))
  have e117 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (d2 (d1 x1 x2) x1) x1) := fun x0 x1 x2 => (((e97 (op x2 (op x1 x2)) x1 x0).symm : (op (op x0 x1) x1) = (op (op (op x2 (op x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e33 x2 x1)) : (op (op (op x2 (op x1 x2)) x1) x1) = (op (d2 (d1 x1 x2) x1) x1)))
  have e394 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op (d2 (d1 x0 x2) x0) x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op (d2 (d1 x0 x2) x0) x0))) (fun (h : M) => ⟨(d1 (op x0 h) x0), (e81 x0 h x2)⟩) (d1 (op x0 (op x3 (op (d2 (d1 x0 x2) x0) x0))) x0) x3 (e81 x0 (op x3 (op (d2 (d1 x0 x2) x0) x0)) x2)
  have e395 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op (d2 (d1 x0 x2) x0) x0))) x0) = x1 := fun x0 x1 x2 => ((e394 x0 x2 x1) : (d1 (op x0 (op x1 (op (d2 (d1 x0 x2) x0) x0))) x0) = x1)
  obtain ⟨d3, e439⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (d2 (d1 x1 x0) x1) x1)) := ⟨fun x0 x1 => (op x0 (op (d2 (d1 x1 x0) x1) x1)), fun x0 x1 => rfl⟩
  have e440 : ∀ (x0 x1 : M), (op x0 (op (d2 (d1 x1 x0) x1) x1)) = (d3 x0 x1) := fun x0 x1 => ((e439 x0 x1).symm : (op x0 (op (d2 (d1 x1 x0) x1) x1)) = (d3 x0 x1))
  have e441 : ∀ (x0 x1 : M), (d1 (op x0 (d3 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) x0)) (e439 x1 x0)) : (d1 (op x0 (d3 x1 x0)) x0) = (d1 (op x0 (op x1 (op (d2 (d1 x0 x1) x0) x0))) x0)).trans ((e395 x0 x1 x1) : (d1 (op x0 (op x1 (op (d2 (d1 x0 x1) x0) x0))) x0) = x1))
  have e461 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (i1 x1 x0) := fun x0 x1 => (((e10 (op x0 (d3 x1 x0)) x0).symm : (op x0 (d3 x1 x0)) = (i1 (d1 (op x0 (d3 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e441 x0 x1)) : (i1 (d1 (op x0 (d3 x1 x0)) x0) x0) = (i1 x1 x0)))
  have e463 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d2 (d3 x2 x1) x2) := fun x0 x1 x2 => (((e51 x0 x1 (d3 x2 x1)) : (op (op x0 x1) x1) = (d2 (d3 x2 x1) (d1 (op x1 (d3 x2 x1)) x1))).trans ((congrArg (fun (h : M) => (d2 (d3 x2 x1) h)) (e441 x1 x2)) : (d2 (d3 x2 x1) (d1 (op x1 (d3 x2 x1)) x1)) = (d2 (d3 x2 x1) x2)))
  have e525 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => ((((e68 x0 x0 x1).symm : (d2 (i1 x0 x1) x1) = (op x0 (op (op x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e117 x0 x1 x0)) : (op x0 (op (op x0 x1) x1)) = (op x0 (op (d2 (d1 x1 x0) x1) x1)))).trans ((e440 x0 x1) : (op x0 (op (d2 (d1 x1 x0) x1) x1)) = (d3 x0 x1)))
  have e590 : ∀ (x0 x1 x2 : M), (op x0 (d2 (d3 x1 x2) x1)) = (d3 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 h)) (e463 x0 x2 x1).symm) : (op x0 (d2 (d3 x1 x2) x1)) = (op x0 (op (op x0 x2) x2))).trans ((e68 x0 x0 x2) : (op x0 (op (op x0 x2) x2)) = (d2 (i1 x0 x2) x2))).trans ((e525 x0 x2) : (d2 (i1 x0 x2) x2) = (d3 x0 x2)))
  have e635 : ∀ (x0 x1 x2 : M), (d3 (d3 x0 x1) x1) = (d3 (d3 x2 x1) x1) := fun x0 x1 x2 => ((((((e590 (d3 x0 x1) x0 x1).symm : (d3 (d3 x0 x1) x1) = (op (d3 x0 x1) (d2 (d3 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op h (d2 (d3 x0 x1) x0))) (e590 x0 x0 x1).symm) : (op (d3 x0 x1) (d2 (d3 x0 x1) x0)) = (op (op x0 (d2 (d3 x0 x1) x0)) (d2 (d3 x0 x1) x0)))).trans ((e97 x2 (d2 (d3 x0 x1) x0) x0).symm : (op (op x0 (d2 (d3 x0 x1) x0)) (d2 (d3 x0 x1) x0)) = (op (op x2 (d2 (d3 x0 x1) x0)) (d2 (d3 x0 x1) x0)))).trans ((e590 (op x2 (d2 (d3 x0 x1) x0)) x0 x1) : (op (op x2 (d2 (d3 x0 x1) x0)) (d2 (d3 x0 x1) x0)) = (d3 (op x2 (d2 (d3 x0 x1) x0)) x1))).trans ((congrArg (fun (h : M) => (d3 h x1)) (e590 x2 x0 x1)) : (d3 (op x2 (d2 (d3 x0 x1) x0)) x1) = (d3 (d3 x2 x1) x1)))
  have e669 : ∀ (x0 x1 x2 : M), (i1 (d3 x0 x1) x1) = (i1 (d3 x2 x1) x1) := fun x0 x1 x2 => ((((e461 x1 (d3 x0 x1)).symm : (i1 (d3 x0 x1) x1) = (op x1 (d3 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e635 x2 x1 x0).symm) : (op x1 (d3 (d3 x0 x1) x1)) = (op x1 (d3 (d3 x2 x1) x1)))).trans ((e461 x1 (d3 x2 x1)) : (op x1 (d3 (d3 x2 x1) x1)) = (i1 (d3 x2 x1) x1)))
  have e710 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x2 x1) := fun x0 x1 x2 => ((((e11 (d3 x0 x1) x1).symm : (d3 x0 x1) = (d1 (i1 (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e669 x2 x1 x0).symm) : (d1 (i1 (d3 x0 x1) x1) x1) = (d1 (i1 (d3 x2 x1) x1) x1))).trans ((e11 (d3 x2 x1) x1) : (d1 (i1 (d3 x2 x1) x1) x1) = (d3 x2 x1)))
  have e713 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 x2 x1) := fun x0 x1 x2 => ((((e461 x1 x0).symm : (i1 x0 x1) = (op x1 (d3 x0 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e710 x2 x1 x0).symm) : (op x1 (d3 x0 x1)) = (op x1 (d3 x2 x1)))).trans ((e461 x1 x2) : (op x1 (d3 x2 x1)) = (i1 x2 x1)))
  have e724 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = x2 := fun x0 x1 x2 => (((e713 (d1 x2 x1) x1 x0).symm : (i1 x0 x1) = (i1 (d1 x2 x1) x1)).trans ((e10 x2 x1) : (i1 (d1 x2 x1) x1) = x2))
  intro ua ub
  exact (e724 ua ua ua).symm.trans (e724 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 (op x0 x1)) x0)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

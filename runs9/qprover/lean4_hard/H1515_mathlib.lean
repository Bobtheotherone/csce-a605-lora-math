import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x3) x1) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x3) x1) (op x0 x0)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x3 x3)) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x3 x3)) x0) x0) = x3)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op (op (op (op c900 c900) c900) c900) (op c900 c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c900 c900) c900) c900) h) c900) c900)) s2_4) : (op (op (op (op (op (op c900 c900) c900) c900) (op c900 c900)) c900) c900) = (op (op (op (op (op (op c900 c900) c900) c900) (op c901 c901)) c900) c900))).trans ((s2_3 c900 c900 c900 c901) : (op (op (op (op (op (op c900 c900) c900) c900) (op c901 c901)) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x3 x3)) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x3 x3)) x0) x0) = x3)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e12 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op (op x0 x1) x2) x0) (op (op x4 x0) (op x4 x0))) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op (op x0 x1) x2) x0) (op h h)) x0), (e6 x0 x1 x2 h)⟩) (op (op (op (op (op x0 x1) x2) x0) (op (op x4 x0) (op x4 x0))) x0) x4 (e6 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op (op x1 x0) x0) x1) (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op (op (op (op x1 x0) x0) x1) (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e13 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op (op x1 x0) x0) x1) (op x0 x0)) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op (op (op x1 x0) x0) x1) (op x0 x0)) x1) x1) = x0))
  have e16 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e13 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x1 (op x0 x1)) (op x0 x1)) x1) (op (op x0 x1) (op x0 x1))) x1)).trans ((e12 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op (op x1 (op x0 x1)) (op x0 x1)) x1) (op (op x0 x1) (op x0 x1))) x1) = x0))
  have e18 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 x1) x2) x0) (op (op (op x4 x0) x0) (op (op x4 x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x2) x0) (op h h)), (e6 x0 x1 x2 h)⟩) (op (op (op (op x0 x1) x2) x0) (op (op (op x4 x0) x0) (op (op x4 x0) x0))) x4 (e6 x0 x1 x2 (op (op x4 x0) x0))
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x0) x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x1) x0) (op x1 x1)) = (d2 x1 x0) := fun x0 x1 => ((e19 x1 x0).symm : (op (op (op (op x0 x1) x1) x0) (op x1 x1)) = (d2 x1 x0))
  have e21 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e19 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op (op x1 x0) x0) x1) (op x0 x0)) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op (op (op x1 x0) x0) x1) (op x0 x0)) x1) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e19 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) x1) (op (op (op x0 x1) x1) (op (op x0 x1) x1)))).trans ((e18 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) x1) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) = x0))
  have e38 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e16 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e21 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e41 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) x0) (op x3 x3)) = (d2 x3 x0) := fun x0 x1 x2 x3 => (((e22 (op (op (op (op x0 x1) x2) x0) (op x3 x3)) x0).symm : (op (op (op (op x0 x1) x2) x0) (op x3 x3)) = (d2 (op (op (op (op (op (op x0 x1) x2) x0) (op x3 x3)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e6 x0 x1 x2 x3)) : (d2 (op (op (op (op (op (op x0 x1) x2) x0) (op x3 x3)) x0) x0) x0) = (d2 x3 x0)))
  have e43 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e15 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e22 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e63 : ∀ (x0 : M), (op (d2 x0 x0) (op x0 x0)) = (d2 x0 (op x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (e20 x0 x0).symm) : (op (d2 x0 x0) (op x0 x0)) = (op (op (op (op (op x0 x0) x0) x0) (op x0 x0)) (op x0 x0))).trans ((e20 (op x0 x0) x0) : (op (op (op (op (op x0 x0) x0) x0) (op x0 x0)) (op x0 x0)) = (d2 x0 (op x0 x0))))
  have e70 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = (d2 (d1 x0 x1) x1) := fun x0 x1 => (((e43 (d2 x0 x1) x1).symm : (d1 (d2 x0 x1) x1) = (d2 (op (d2 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e38 x0 x1)) : (d2 (op (d2 x0 x1) x1) x1) = (d2 (d1 x0 x1) x1)))
  have e72 : ∀ (x0 : M), (op (d2 (i1 x0) (i1 x0)) x0) = (d2 (i1 x0) x0) := fun x0 => ((((congrArg (fun (h : M) => (op (d2 (i1 x0) (i1 x0)) h)) (e7 x0).symm) : (op (d2 (i1 x0) (i1 x0)) x0) = (op (d2 (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0)))).trans ((e63 (i1 x0)) : (op (d2 (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) = (d2 (i1 x0) (op (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (d2 (i1 x0) h)) (e7 x0)) : (d2 (i1 x0) (op (i1 x0) (i1 x0))) = (d2 (i1 x0) x0)))
  have e78 : ∀ (x0 : M), (d2 (d1 (i1 x0) x0) x0) = (d2 (i1 x0) (i1 x0)) := fun x0 => ((((e70 (i1 x0) x0).symm : (d2 (d1 (i1 x0) x0) x0) = (d1 (d2 (i1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e72 x0).symm) : (d1 (d2 (i1 x0) x0) x0) = (d1 (op (d2 (i1 x0) (i1 x0)) x0) x0))).trans ((e16 (d2 (i1 x0) (i1 x0)) x0) : (d1 (op (d2 (i1 x0) (i1 x0)) x0) x0) = (d2 (i1 x0) (i1 x0))))
  have e80 : ∀ (x0 : M), (d1 (d2 (i1 x0) (i1 x0)) x0) = (d2 (d2 (i1 x0) x0) x0) := fun x0 => (((e43 (d2 (i1 x0) (i1 x0)) x0).symm : (d1 (d2 (i1 x0) (i1 x0)) x0) = (d2 (op (d2 (i1 x0) (i1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e72 x0)) : (d2 (op (d2 (i1 x0) (i1 x0)) x0) x0) = (d2 (d2 (i1 x0) x0) x0)))
  have e101 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) x0) x3) = (d2 (i1 x3) x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x2) x0) h)) (e7 x3).symm) : (op (op (op (op x0 x1) x2) x0) x3) = (op (op (op (op x0 x1) x2) x0) (op (i1 x3) (i1 x3)))).trans ((e41 x0 x1 x2 (i1 x3)) : (op (op (op (op x0 x1) x2) x0) (op (i1 x3) (i1 x3))) = (d2 (i1 x3) x0)))
  have e108 : ∀ (x0 x1 : M), (op (d2 x0 x0) (op x1 x1)) = (d2 x1 (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e41 x0 x0 x0 x0).symm) : (op (d2 x0 x0) (op x1 x1)) = (op (op (op (op (op x0 x0) x0) x0) (op x0 x0)) (op x1 x1))).trans ((e41 (op x0 x0) x0 x0 x1) : (op (op (op (op (op x0 x0) x0) x0) (op x0 x0)) (op x1 x1)) = (d2 x1 (op x0 x0))))
  have e175 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 (i1 x0) x1) x0) = (op (op (op x1 x2) x3) x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e101 x1 x2 x3 x0).symm) : (d1 (d2 (i1 x0) x1) x0) = (d1 (op (op (op (op x1 x2) x3) x1) x0) x0)).trans ((e16 (op (op (op x1 x2) x3) x1) x0) : (d1 (op (op (op (op x1 x2) x3) x1) x0) x0) = (op (op (op x1 x2) x3) x1)))
  have e289 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (d2 (i1 x0) (i1 x0)) := fun x0 x1 x2 => ((((e175 x0 x0 x1 x2).symm : (op (op (op x0 x1) x2) x0) = (d1 (d2 (i1 x0) x0) x0)).trans ((e70 (i1 x0) x0) : (d1 (d2 (i1 x0) x0) x0) = (d2 (d1 (i1 x0) x0) x0))).trans ((e78 x0) : (d2 (d1 (i1 x0) x0) x0) = (d2 (i1 x0) (i1 x0))))
  have e309 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 (d2 (i1 x0) x0) x0) := fun x0 x1 x2 => ((((e16 (op (op x0 x1) x2) x0).symm : (op (op x0 x1) x2) = (d1 (op (op (op x0 x1) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e289 x0 x1 x2)) : (d1 (op (op (op x0 x1) x2) x0) x0) = (d1 (d2 (i1 x0) (i1 x0)) x0))).trans ((e80 x0) : (d1 (d2 (i1 x0) (i1 x0)) x0) = (d2 (d2 (i1 x0) x0) x0)))
  have e324 : ∀ (x0 x1 : M), (op x0 x1) = (i1 (d2 (d2 (i1 x0) x0) x0)) := fun x0 x1 => (((e8 (op x0 x1)).symm : (op x0 x1) = (i1 (op (op x0 x1) (op x0 x1)))).trans ((congrArg (fun (h : M) => (i1 h)) (e309 x0 x1 (op x0 x1))) : (i1 (op (op x0 x1) (op x0 x1))) = (i1 (d2 (d2 (i1 x0) x0) x0))))
  have e399 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (i1 (op (op x0 x2) x3)) := fun x0 x1 x2 x3 => (((e324 x0 x1) : (op x0 x1) = (i1 (d2 (d2 (i1 x0) x0) x0))).trans ((congrArg (fun (h : M) => (i1 h)) (e309 x0 x2 x3).symm) : (i1 (d2 (d2 (i1 x0) x0) x0)) = (i1 (op (op x0 x2) x3))))
  have e403 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((e8 (op x0 x1)).symm : (op x0 x1) = (i1 (op (op x0 x1) (op x0 x1)))).trans ((e399 x0 x2 x1 (op x0 x1)).symm : (i1 (op (op x0 x1) (op x0 x1))) = (op x0 x2)))
  have e479 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e403 x0 x0 x1).symm) : (i1 (op x0 x1)) = (i1 (op x0 x0))).trans ((e8 x0) : (i1 (op x0 x0)) = x0))
  have e480 : ∀ (x0 x1 : M), (op (i1 x0) x1) = x0 := fun x0 x1 => (((e403 (i1 x0) (i1 x0) x1).symm : (op (i1 x0) x1) = (op (i1 x0) (i1 x0))).trans ((e7 x0) : (op (i1 x0) (i1 x0)) = x0))
  have e503 : ∀ (x0 x1 : M), (d1 x0 x1) = (i1 x0) := fun x0 x1 => (((e479 (d1 x0 x1) x1).symm : (d1 x0 x1) = (i1 (op (d1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e15 x0 x1)) : (i1 (op (d1 x0 x1) x1)) = (i1 x0)))
  have e505 : ∀ (x0 x1 : M), (i1 (d1 x0 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e38 x0 x1).symm) : (i1 (d1 x0 x1)) = (i1 (op (d2 x0 x1) x1))).trans ((e479 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1)) = (d2 x0 x1)))
  have e543 : ∀ (x0 x1 : M), (d2 x0 x1) = (i1 (i1 x0)) := fun x0 x1 => (((e505 x0 x1).symm : (d2 x0 x1) = (i1 (d1 x0 x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e503 x0 x1)) : (i1 (d1 x0 x1)) = (i1 (i1 x0))))
  have e544 : ∀ (x0 x1 : M), (i1 x0) = (i1 (i1 x1)) := fun x0 x1 => (((((e480 (i1 x0) (op x1 x1)).symm : (i1 x0) = (op (i1 (i1 x0)) (op x1 x1))).trans ((congrArg (fun (h : M) => (op h (op x1 x1))) (e543 x0 x0).symm) : (op (i1 (i1 x0)) (op x1 x1)) = (op (d2 x0 x0) (op x1 x1)))).trans ((e108 x0 x1) : (op (d2 x0 x0) (op x1 x1)) = (d2 x1 (op x0 x0)))).trans ((e543 x1 (op x0 x0)) : (d2 x1 (op x0 x0)) = (i1 (i1 x1))))
  have e591 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => ((((e544 x0 (d2 (d2 (i1 x1) x1) x1)) : (i1 x0) = (i1 (i1 (d2 (d2 (i1 x1) x1) x1)))).trans ((congrArg (fun (h : M) => (i1 h)) (e324 x1 x0).symm) : (i1 (i1 (d2 (d2 (i1 x1) x1) x1))) = (i1 (op x1 x0)))).trans ((e479 x1 x0) : (i1 (op x1 x0)) = x1))
  intro ua ub
  exact (e591 ua ua).symm.trans (e591 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x3) x1) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x1)) (op (op x0 x2) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x1)) (op (op x0 x2) x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x2) x1)) (op x0 x0)) = x1)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op (op (op c900 c900) (op c900 c900)) (op (op c900 c910) c900)) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) (op c900 c900)) h) (op c900 c900))) s2_4) : (op (op (op (op c900 c900) (op c900 c900)) (op (op c900 c910) c900)) (op c900 c900)) = (op (op (op (op c900 c900) (op c900 c900)) (op (op c901 c910) c901)) (op c900 c900)))).trans ((s2_3 c900 c901 c910) : (op (op (op (op c900 c900) (op c900 c900)) (op (op c901 c910) c901)) (op c900 c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x2) x1)) (op x0 x0)) = x1)
  have e5 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) (op x0 x0)) (op (op (op x3 (op x0 x0)) x2) (op x3 (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 x0) (op x0 x0)) (op (op h x2) h)), (e4 x0 h x2)⟩) (op (op (op x0 x0) (op x0 x0)) (op (op (op x3 (op x0 x0)) x2) (op x3 (op x0 x0)))) x3 (e4 x0 (op x3 (op x0 x0)) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x1) (op x1 x1)) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (op (op x1 x1) (op x1 x1)) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 x1) (op x1 x1)) (op (op x0 x0) x0)) (op x1 x1))).trans ((e4 x1 x0 x0) : (op (op (op (op x1 x1) (op x1 x1)) (op (op x0 x0) x0)) (op x1 x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e10 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 x1) (op x1 x1)) (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op x0 (op x1 x1))))).trans ((e9 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 x1) (op x1 x1)) (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (op (op (op x2 x2) (op x2 x2)) x0) (op x2 x2)) := fun x0 x1 x2 => (((e4 x2 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (op (op (op x2 x2) (op x2 x2)) (op (op (i1 x0 x1) x1) (i1 x0 x1))) (op x2 x2))).trans ((congrArg (fun (h : M) => (op (op (op (op x2 x2) (op x2 x2)) h) (op x2 x2))) (e5 x0 x1)) : (op (op (op (op x2 x2) (op x2 x2)) (op (op (i1 x0 x1) x1) (i1 x0 x1))) (op x2 x2)) = (op (op (op (op x2 x2) (op x2 x2)) x0) (op x2 x2))))
  have e22 : ∀ (x0 x1 : M), (i1 (op x0 (d1 x0 x1)) (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op h (d1 x0 x1)) (op x1 x1))) (e12 x0 x1).symm) : (i1 (op x0 (d1 x0 x1)) (op x1 x1)) = (i1 (op (op (d1 x0 x1) (op x1 x1)) (d1 x0 x1)) (op x1 x1))).trans ((e6 (d1 x0 x1) (op x1 x1)) : (i1 (op (op (d1 x0 x1) (op x1 x1)) (d1 x0 x1)) (op x1 x1)) = (d1 x0 x1)))
  have e33 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x0) x2) = x0 := fun x0 x1 x2 => (((e18 (op (op x0 x1) x0) x2 x0) : (i1 (op (op x0 x1) x0) x2) = (op (op (op (op x0 x0) (op x0 x0)) (op (op x0 x1) x0)) (op x0 x0))).trans ((e4 x0 x0 x1) : (op (op (op (op x0 x0) (op x0 x0)) (op (op x0 x1) x0)) (op x0 x0)) = x0))
  have e38 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x2) x1) (i1 x3 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op (op h x1) h), (e33 h x1 x2)⟩) (op (op (i1 x3 x2) x1) (i1 x3 x2)) x3 (e33 (i1 x3 x2) x1 x2)
  obtain ⟨d2, e39⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (i1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e39 x0)) : (i1 (d2 x0) x1) = (i1 (op (op x0 x0) x0) x1)).trans ((e33 x0 x0 x1) : (i1 (op (op x0 x0) x0) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d2 (i1 x0 x1)) = x0 := fun x0 x1 => (((e39 (i1 x0 x1)) : (d2 (i1 x0 x1)) = (op (op (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e38 (i1 x0 x1) x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x0))
  have e43 : ∀ (x0 x1 x2 : M), (op (op (i1 x0 x1) x2) (i1 x0 x1)) = x0 := fun x0 x1 x2 => ((e38 x2 x1 x0) : (op (op (i1 x0 x1) x2) (i1 x0 x1)) = x0)
  have e44 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1)) (e5 x0 x2).symm) : (i1 x0 x1) = (i1 (op (op (i1 x0 x2) x2) (i1 x0 x2)) x1)).trans ((e33 (i1 x0 x2) x2 x1) : (i1 (op (op (i1 x0 x2) x2) (i1 x0 x2)) x1) = (i1 x0 x2)))
  have e53 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e41 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (i1 (d2 x0) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (i1 (d2 x0) x1))) (e41 x0 x1).symm) : (op (op x0 x1) (i1 (d2 x0) x1)) = (op (op (i1 (d2 x0) x1) x1) (i1 (d2 x0) x1)))).trans ((e5 (d2 x0) x1) : (op (op (i1 (d2 x0) x1) x1) (i1 (d2 x0) x1)) = (d2 x0)))
  have e58 : ∀ (x0 x1 : M), (op x0 (d1 x0 x1)) = (d2 (d1 x0 x1)) := fun x0 x1 => (((e42 (op x0 (d1 x0 x1)) (op x1 x1)).symm : (op x0 (d1 x0 x1)) = (d2 (i1 (op x0 (d1 x0 x1)) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d2 h)) (e22 x0 x1)) : (d2 (i1 (op x0 (d1 x0 x1)) (op x1 x1))) = (d2 (d1 x0 x1))))
  have e72 : ∀ (x0 x1 x2 x3 : M), (op (op (i1 x0 x1) x2) (i1 x0 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h x2) (i1 x0 x3))) (e44 x0 x3 x1).symm) : (op (op (i1 x0 x1) x2) (i1 x0 x3)) = (op (op (i1 x0 x3) x2) (i1 x0 x3))).trans ((e43 x0 x3 x2) : (op (op (i1 x0 x3) x2) (i1 x0 x3)) = x0))
  have e75 : ∀ (x0 x1 : M), (op (d2 x0) (op x0 x1)) = (d2 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 x1))) (e53 x0 x1).symm) : (op (d2 x0) (op x0 x1)) = (op (op (op x0 x1) x0) (op x0 x1))).trans ((e53 (op x0 x1) x0) : (op (op (op x0 x1) x0) (op x0 x1)) = (d2 (op x0 x1))))
  have e85 : ∀ (x0 : M), (d1 (d2 (op x0 x0)) x0) = (d2 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e75 x0 x0).symm) : (d1 (d2 (op x0 x0)) x0) = (d1 (op (d2 x0) (op x0 x0)) x0)).trans ((e13 (d2 x0) x0) : (d1 (op (d2 x0) (op x0 x0)) x0) = (d2 x0)))
  have e89 : ∀ (x0 x1 x2 : M), (op (d2 (op (i1 x0 x1) x2)) x0) = (d2 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (d2 (op (i1 x0 x1) x2)) h)) (e72 x0 x1 x2 x0).symm) : (op (d2 (op (i1 x0 x1) x2)) x0) = (op (d2 (op (i1 x0 x1) x2)) (op (op (i1 x0 x1) x2) (i1 x0 x0)))).trans ((e75 (op (i1 x0 x1) x2) (i1 x0 x0)) : (op (d2 (op (i1 x0 x1) x2)) (op (op (i1 x0 x1) x2) (i1 x0 x0))) = (d2 (op (op (i1 x0 x1) x2) (i1 x0 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e72 x0 x1 x2 x0)) : (d2 (op (op (i1 x0 x1) x2) (i1 x0 x0))) = (d2 x0)))
  have e99 : ∀ (x0 x1 x2 : M), (d2 (op (i1 (op x0 x0) x1) x2)) = (d2 x0) := fun x0 x1 x2 => ((((e13 (d2 (op (i1 (op x0 x0) x1) x2)) x0).symm : (d2 (op (i1 (op x0 x0) x1) x2)) = (d1 (op (d2 (op (i1 (op x0 x0) x1) x2)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e89 (op x0 x0) x1 x2)) : (d1 (op (d2 (op (i1 (op x0 x0) x1) x2)) (op x0 x0)) x0) = (d1 (d2 (op x0 x0)) x0))).trans ((e85 x0) : (d1 (d2 (op x0 x0)) x0) = (d2 x0)))
  have e105 : ∀ (x0 x1 x2 : M), (op (i1 (op x0 x0) x1) x2) = x0 := fun x0 x1 x2 => ((((e41 (op (i1 (op x0 x0) x1) x2) x0).symm : (op (i1 (op x0 x0) x1) x2) = (i1 (d2 (op (i1 (op x0 x0) x1) x2)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e99 x0 x1 x2)) : (i1 (d2 (op (i1 (op x0 x0) x1) x2)) x0) = (i1 (d2 x0) x0))).trans ((e41 x0 x0) : (i1 (d2 x0) x0) = x0))
  have e110 : ∀ (x1 x2 x3 : M), (i1 (op (op x3 x2) (op x3 x2)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(i1 (op h h) x1), (e105 h x1 x2)⟩) (i1 (op (op x3 x2) (op x3 x2)) x1) x3 (e105 (op x3 x2) x1 x2)
  obtain ⟨d3, e111⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i1 (op x0 x0) x0) := ⟨fun x0 => (i1 (op x0 x0) x0), fun x0 => rfl⟩
  have e113 : ∀ (x0 x1 : M), (op (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e111 x0)) : (op (d3 x0) x1) = (op (i1 (op x0 x0) x0) x1)).trans ((e105 x0 x0 x1) : (op (i1 (op x0 x0) x0) x1) = x0))
  have e114 : ∀ (x0 x1 : M), (d3 (op x0 x1)) = x0 := fun x0 x1 => (((e111 (op x0 x1)) : (d3 (op x0 x1)) = (i1 (op (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((e110 (op x0 x1) x1 x0) : (i1 (op (op x0 x1) (op x0 x1)) (op x0 x1)) = x0))
  have e123 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (op (op x2 x2) x0) x2) := fun x0 x1 x2 => (((((e18 x0 x1 (i1 (op x2 x2) x0)) : (i1 x0 x1) = (op (op (op (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0)) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))) x0) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0)))).trans ((congrArg (fun (h : M) => (op (op (op h (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))) x0) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0)))) (e105 x2 x0 (i1 (op x2 x2) x0))) : (op (op (op (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0)) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))) x0) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))) = (op (op (op x2 (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))) x0) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))))).trans ((congrArg (fun (h : M) => (op (op (op x2 h) x0) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0)))) (e105 x2 x0 (i1 (op x2 x2) x0))) : (op (op (op x2 (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))) x0) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))) = (op (op (op x2 x2) x0) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))))).trans ((congrArg (fun (h : M) => (op (op (op x2 x2) x0) h)) (e105 x2 x0 (i1 (op x2 x2) x0))) : (op (op (op x2 x2) x0) (op (i1 (op x2 x2) x0) (i1 (op x2 x2) x0))) = (op (op (op x2 x2) x0) x2)))
  have e130 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e113 x0 (op x1 x1)).symm) : (d1 x0 x1) = (d1 (op (d3 x0) (op x1 x1)) x1)).trans ((e13 (d3 x0) x1) : (d1 (op (d3 x0) (op x1 x1)) x1) = (d3 x0)))
  have e133 : ∀ (x0 x1 : M), (d2 (d1 (d3 x0) x1)) = x0 := fun x0 x1 => (((e58 (d3 x0) x1).symm : (d2 (d1 (d3 x0) x1)) = (op (d3 x0) (d1 (d3 x0) x1))).trans ((e113 x0 (d1 (d3 x0) x1)) : (op (d3 x0) (d1 (d3 x0) x1)) = x0))
  have e140 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d2 x0)) := fun x0 x1 => (((e114 (op x0 x1) x0).symm : (op x0 x1) = (d3 (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e53 x0 x1)) : (d3 (op (op x0 x1) x0)) = (d3 (d2 x0))))
  have e164 : ∀ (x0 : M), (d2 (d3 (d3 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e130 (d3 x0) x0).symm) : (d2 (d3 (d3 x0))) = (d2 (d1 (d3 x0) x0))).trans ((e133 x0 x0) : (d2 (d1 (d3 x0) x0)) = x0))
  have e165 : ∀ (x1 : M), (d3 (d3 (d2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(d3 (d3 h)), (e164 h)⟩) (d3 (d3 (d2 x1))) x1 (e164 (d2 x1))
  have e166 : ∀ (x0 : M), (d3 (d3 (d2 x0))) = x0 := fun x0 => ((e165 x0) : (d3 (d3 (d2 x0))) = x0)
  have e169 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e164 x0).symm) : (i1 x0 x1) = (i1 (d2 (d3 (d3 x0))) x1)).trans ((e41 (d3 (d3 x0)) x1) : (i1 (d2 (d3 (d3 x0))) x1) = (d3 (d3 x0))))
  have e172 : ∀ (x0 : M), (d2 (d3 x0)) = (d3 (d2 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 (d3 h))) (e166 x0).symm) : (d2 (d3 x0)) = (d2 (d3 (d3 (d3 (d2 x0)))))).trans ((e164 (d3 (d2 x0))) : (d2 (d3 (d3 (d3 (d2 x0))))) = (d3 (d2 x0))))
  have e173 : ∀ (x0 x1 : M), (d3 (d3 x0)) = (d3 (d2 (d2 x1))) := fun x0 x1 => ((((((((e169 x0 x0).symm : (d3 (d3 x0)) = (i1 x0 x0)).trans ((e123 x0 x0 x1) : (i1 x0 x0) = (op (op (op x1 x1) x0) x1))).trans ((congrArg (fun (h : M) => (op (op h x0) x1)) (e140 x1 x1)) : (op (op (op x1 x1) x0) x1) = (op (op (d3 (d2 x1)) x0) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e140 (d3 (d2 x1)) x0)) : (op (op (d3 (d2 x1)) x0) x1) = (op (d3 (d2 (d3 (d2 x1)))) x1))).trans ((congrArg (fun (h : M) => (op (d3 h) x1)) (e172 (d2 x1))) : (op (d3 (d2 (d3 (d2 x1)))) x1) = (op (d3 (d3 (d2 (d2 x1)))) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e166 (d2 x1))) : (op (d3 (d3 (d2 (d2 x1)))) x1) = (op (d2 x1) x1))).trans ((e140 (d2 x1) x1) : (op (d2 x1) x1) = (d3 (d2 (d2 x1)))))
  have e174 : ∀ (x0 x1 : M), (d3 (d2 (d2 x0))) = x1 := fun x0 x1 => (((e173 (d2 x1) x0).symm : (d3 (d2 (d2 x0))) = (d3 (d3 (d2 x1)))).trans ((e166 x1) : (d3 (d3 (d2 x1))) = x1))
  intro ua ub
  exact (e174 ua ua).symm.trans (e174 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x1)) (op (op x0 x2) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

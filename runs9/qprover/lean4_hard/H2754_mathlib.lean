import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x2 x0)) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x2 x0)) (op (op x1 x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x2 x1)) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x2 x1)) (op (op x0 x0) x0))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op c900 c900) (op (op c900 (op c910 c900)) (op (op c900 c900) c900)))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op h (op (op c900 c900) c900)))) s2_4) : (op (op c900 c900) (op (op c900 (op c910 c900)) (op (op c900 c900) c900))) = (op (op c900 c900) (op (op c901 (op c910 c901)) (op (op c900 c900) c900))))).trans ((s2_3 c900 c901 c910) : (op (op c900 c900) (op (op c901 (op c910 c901)) (op (op c900 c900) c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x2 x1)) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x2 x1)) (op (op x0 x0) x0))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) x3) (op x2 (op (op x0 x0) x3))) (op (op x0 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op h (op x2 h)) (op (op x0 x0) x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 x0) x3) (op x2 (op (op x0 x0) x3))) (op (op x0 x0) x0)) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x0 x0)) (op (op x1 x1) x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op x1 (op x1 x1)) (op (op x0 x0) x0)))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op (op x1 (op x1 x1)) (op (op x0 x0) x0))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op x0 x0) x1) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) (op (op x0 x0) x0))).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op (op (op (op x0 x0) x1) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) (op (op x0 x0) x0)) = x1))
  have e18 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (op x2 x2) (op x0 (op (op x2 x2) x2))) := fun x0 x1 x2 => (((e4 x2 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (op x2 x2) (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op (op x2 x2) x2)))).trans ((congrArg (fun (h : M) => (op (op x2 x2) (op h (op (op x2 x2) x2)))) (e5 x0 x1)) : (op (op x2 x2) (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op (op x2 x2) x2))) = (op (op x2 x2) (op x0 (op (op x2 x2) x2)))))
  have e33 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => (((e18 (op x0 (op x1 x0)) x2 x0) : (i1 (op x0 (op x1 x0)) x2) = (op (op x0 x0) (op (op x0 (op x1 x0)) (op (op x0 x0) x0)))).trans ((e4 x0 x0 x1) : (op (op x0 x0) (op (op x0 (op x1 x0)) (op (op x0 x0) x0))) = x0))
  have e35 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x2) = (op x0 (op (op x2 x2) x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e18 x0 x1 x2)) : (d1 (i1 x0 x1) x2) = (d1 (op (op x2 x2) (op x0 (op (op x2 x2) x2))) x2)).trans ((e13 x2 (op x0 (op (op x2 x2) x2))) : (d1 (op (op x2 x2) (op x0 (op (op x2 x2) x2))) x2) = (op x0 (op (op x2 x2) x2))))
  have e38 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2) (op x1 (i1 x3 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op h (op x1 h)), (e33 h x1 x2)⟩) (op (i1 x3 x2) (op x1 (i1 x3 x2))) x3 (e33 (i1 x3 x2) x1 x2)
  obtain ⟨d2, e39⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (i1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e39 x0)) : (i1 (d2 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e33 x0 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d2 (i1 x0 x1)) = x0 := fun x0 x1 => (((e39 (i1 x0 x1)) : (d2 (i1 x0 x1)) = (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e38 (i1 x0 x1) x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1))) = x0))
  have e53 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d2 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e41 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (i1 (d2 x0) x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 (i1 (d2 x0) x1)))) (e41 x0 x1).symm) : (op x0 (op x1 (i1 (d2 x0) x1))) = (op (i1 (d2 x0) x1) (op x1 (i1 (d2 x0) x1))))).trans ((e5 (d2 x0) x1) : (op (i1 (d2 x0) x1) (op x1 (i1 (d2 x0) x1))) = (d2 x0)))
  have e70 : ∀ (x0 x1 : M), (i1 x0 x1) = (op (op x0 x0) (d2 x0)) := fun x0 x1 => (((e18 x0 x1 x0) : (i1 x0 x1) = (op (op x0 x0) (op x0 (op (op x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (e53 x0 (op x0 x0))) : (op (op x0 x0) (op x0 (op (op x0 x0) x0))) = (op (op x0 x0) (d2 x0))))
  have e71 : ∀ (x0 x1 : M), (op (op x0 x1) (d2 x1)) = (d2 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e53 x1 x0).symm) : (op (op x0 x1) (d2 x1)) = (op (op x0 x1) (op x1 (op x0 x1)))).trans ((e53 (op x0 x1) x1) : (op (op x0 x1) (op x1 (op x0 x1))) = (d2 (op x0 x1))))
  have e77 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x0) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e70 x0 x1)) : (d1 (i1 x0 x1) x0) = (d1 (op (op x0 x0) (d2 x0)) x0)).trans ((e13 x0 (d2 x0)) : (d1 (op (op x0 x0) (d2 x0)) x0) = (d2 x0)))
  have e80 : ∀ (x0 : M), (d2 (op (op x0 x0) (d2 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e70 x0 x0).symm) : (d2 (op (op x0 x0) (d2 x0))) = (d2 (i1 x0 x0))).trans ((e42 x0 x0) : (d2 (i1 x0 x0)) = x0))
  have e83 : ∀ (x0 : M), (d1 x0 (d2 x0)) = (d2 (d2 x0)) := fun x0 => (((congrArg (fun (h : M) => (d1 h (d2 x0))) (e41 x0 x0).symm) : (d1 x0 (d2 x0)) = (d1 (i1 (d2 x0) x0) (d2 x0))).trans ((e77 (d2 x0) x0) : (d1 (i1 (d2 x0) x0) (d2 x0)) = (d2 (d2 x0))))
  have e87 : ∀ (x1 : M), (op (op (d2 x1) (d2 x1)) (d2 (d2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(op (op h h) (d2 h)), (e80 h)⟩) (op (op (d2 x1) (d2 x1)) (d2 (d2 x1))) x1 (e80 (d2 x1))
  obtain ⟨d3, e88⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) (d2 x0)) := ⟨fun x0 => (op (op x0 x0) (d2 x0)), fun x0 => rfl⟩
  have e89 : ∀ (x0 : M), (op (op x0 x0) (d2 x0)) = (d3 x0) := fun x0 => ((e88 x0).symm : (op (op x0 x0) (d2 x0)) = (d3 x0))
  have e90 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e88 x0)) : (d2 (d3 x0)) = (d2 (op (op x0 x0) (d2 x0)))).trans ((e80 x0) : (d2 (op (op x0 x0) (d2 x0))) = x0))
  have e91 : ∀ (x0 : M), (d3 (d2 x0)) = x0 := fun x0 => (((e88 (d2 x0)) : (d3 (d2 x0)) = (op (op (d2 x0) (d2 x0)) (d2 (d2 x0)))).trans ((e87 x0) : (op (op (d2 x0) (d2 x0)) (d2 (d2 x0))) = x0))
  have e96 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e90 x0).symm) : (i1 x0 x1) = (i1 (d2 (d3 x0)) x1)).trans ((e41 (d3 x0) x1) : (i1 (d2 (d3 x0)) x1) = (d3 x0)))
  have e98 : ∀ (x0 : M), (d1 (d3 x0) x0) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (d1 (d3 x0) h)) (e90 x0).symm) : (d1 (d3 x0) x0) = (d1 (d3 x0) (d2 (d3 x0)))).trans ((e83 (d3 x0)) : (d1 (d3 x0) (d2 (d3 x0))) = (d2 (d2 (d3 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e90 x0)) : (d2 (d2 (d3 x0))) = (d2 x0)))
  have e102 : ∀ (x0 : M), (op (d2 x0) (d3 x0)) = (d2 (d2 x0)) := fun x0 => (((congrArg (fun (h : M) => (op (d2 x0) h)) (e89 x0).symm) : (op (d2 x0) (d3 x0)) = (op (d2 x0) (op (op x0 x0) (d2 x0)))).trans ((e53 (d2 x0) (op x0 x0)) : (op (d2 x0) (op (op x0 x0) (d2 x0))) = (d2 (d2 x0))))
  have e108 : ∀ (x0 : M), (op x0 (d3 (d3 x0))) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (op h (d3 (d3 x0)))) (e90 x0).symm) : (op x0 (d3 (d3 x0))) = (op (d2 (d3 x0)) (d3 (d3 x0)))).trans ((e102 (d3 x0)) : (op (d2 (d3 x0)) (d3 (d3 x0))) = (d2 (d2 (d3 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e90 x0)) : (d2 (d2 (d3 x0))) = (d2 x0)))
  have e116 : ∀ (x0 : M), (d2 (op x0 x0)) = (d3 x0) := fun x0 => (((e71 x0 x0).symm : (d2 (op x0 x0)) = (op (op x0 x0) (d2 x0))).trans ((e89 x0) : (op (op x0 x0) (d2 x0)) = (d3 x0)))
  have e118 : ∀ (x0 : M), (op x0 x0) = (d3 (d3 x0)) := fun x0 => (((e91 (op x0 x0)).symm : (op x0 x0) = (d3 (d2 (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e116 x0)) : (d3 (d2 (op x0 x0))) = (d3 (d3 x0))))
  have e123 : ∀ (x0 x1 : M), (op (d3 (d3 x0)) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1 x0))) (e118 x0).symm) : (op (d3 (d3 x0)) (d1 x1 x0)) = (op (op x0 x0) (d1 x1 x0))).trans ((e12 x0 x1) : (op (op x0 x0) (d1 x1 x0)) = x1))
  have e124 : ∀ (x0 x2 : M), (d1 (op (d3 (d3 x0)) x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (d3 (d3 x0)) h)) (fun (h : M) => ⟨(d1 h x0), (e123 x0 h)⟩) (d1 (op (d3 (d3 x0)) x2) x0) x2 (e123 x0 (op (d3 (d3 x0)) x2))
  have e125 : ∀ (x0 x1 : M), (d1 (op (d3 (d3 x0)) x1) x0) = x1 := fun x0 x1 => ((e124 x0 x1) : (d1 (op (d3 (d3 x0)) x1) x0) = x1)
  have e128 : ∀ (x0 x1 : M), (op x0 (d3 (d3 x1))) = (d2 x1) := fun x0 x1 => (((((e125 x1 (op x0 (d3 (d3 x1)))).symm : (op x0 (d3 (d3 x1))) = (d1 (op (d3 (d3 x1)) (op x0 (d3 (d3 x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e53 (d3 (d3 x1)) x0)) : (d1 (op (d3 (d3 x1)) (op x0 (d3 (d3 x1)))) x1) = (d1 (d2 (d3 (d3 x1))) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e90 (d3 x1))) : (d1 (d2 (d3 (d3 x1))) x1) = (d1 (d3 x1) x1))).trans ((e98 x1) : (d1 (d3 x1) x1) = (d2 x1)))
  have e131 : ∀ (x0 : M), (d3 (d3 (d3 (d3 x0)))) = (d2 x0) := fun x0 => (((((e125 x0 (d3 (d3 (d3 (d3 x0))))).symm : (d3 (d3 (d3 (d3 x0)))) = (d1 (op (d3 (d3 x0)) (d3 (d3 (d3 (d3 x0))))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e108 (d3 (d3 x0)))) : (d1 (op (d3 (d3 x0)) (d3 (d3 (d3 (d3 x0))))) x0) = (d1 (d2 (d3 (d3 x0))) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e90 (d3 x0))) : (d1 (d2 (d3 (d3 x0))) x0) = (d1 (d3 x0) x0))).trans ((e98 x0) : (d1 (d3 x0) x0) = (d2 x0)))
  have e135 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d2 (d2 x0)) := fun x0 => (((e90 (d3 (d3 (d3 x0)))).symm : (d3 (d3 (d3 x0))) = (d2 (d3 (d3 (d3 (d3 x0)))))).trans ((congrArg (fun (h : M) => (d2 h)) (e131 x0)) : (d2 (d3 (d3 (d3 (d3 x0))))) = (d2 (d2 x0))))
  have e141 : ∀ (x0 x1 : M), (op x0 (d2 x1)) = (d3 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e131 x1).symm) : (op x0 (d2 x1)) = (op x0 (d3 (d3 (d3 (d3 x1)))))).trans ((e128 x0 (d3 (d3 x1))) : (op x0 (d3 (d3 (d3 (d3 x1))))) = (d2 (d3 (d3 x1))))).trans ((e90 (d3 x1)) : (d2 (d3 (d3 x1))) = (d3 x1)))
  have e142 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d3 x1)) := fun x0 x1 => (((((congrArg (fun (h : M) => (op x0 h)) (e91 x1).symm) : (op x0 x1) = (op x0 (d3 (d2 x1)))).trans ((congrArg (fun (h : M) => (op x0 (d3 h))) (e131 x1).symm) : (op x0 (d3 (d2 x1))) = (op x0 (d3 (d3 (d3 (d3 (d3 x1)))))))).trans ((e128 x0 (d3 (d3 (d3 x1)))) : (op x0 (d3 (d3 (d3 (d3 (d3 x1)))))) = (d2 (d3 (d3 (d3 x1)))))).trans ((e90 (d3 (d3 x1))) : (d2 (d3 (d3 (d3 x1)))) = (d3 (d3 x1))))
  have e145 : ∀ (x0 x1 : M), (d1 (d3 x0) x1) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e141 (d3 (d3 x1)) x0).symm) : (d1 (d3 x0) x1) = (d1 (op (d3 (d3 x1)) (d2 x0)) x1)).trans ((e125 x1 (d2 x0)) : (d1 (op (d3 (d3 x1)) (d2 x0)) x1) = (d2 x0)))
  have e146 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 (d2 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e91 x0).symm) : (d1 x0 x1) = (d1 (d3 (d2 x0)) x1)).trans ((e145 (d2 x0) x1) : (d1 (d3 (d2 x0)) x1) = (d2 (d2 x0))))
  have e148 : ∀ (x0 x1 : M), (d2 x0) = (d2 x1) := fun x0 x1 => ((((((((((congrArg (fun (h : M) => (d2 h)) (e90 x0).symm) : (d2 x0) = (d2 (d2 (d3 x0)))).trans ((e146 (d3 x0) x1).symm : (d2 (d2 (d3 x0))) = (d1 (d3 x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e96 x0 x0).symm) : (d1 (d3 x0) x1) = (d1 (i1 x0 x0) x1))).trans ((e35 x0 x0 x1) : (d1 (i1 x0 x0) x1) = (op x0 (op (op x1 x1) x1)))).trans ((congrArg (fun (h : M) => (op x0 (op h x1))) (e142 x1 x1)) : (op x0 (op (op x1 x1) x1)) = (op x0 (op (d3 (d3 x1)) x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e142 (d3 (d3 x1)) x1)) : (op x0 (op (d3 (d3 x1)) x1)) = (op x0 (d3 (d3 x1))))).trans ((e142 x0 (d3 (d3 x1))) : (op x0 (d3 (d3 x1))) = (d3 (d3 (d3 (d3 x1)))))).trans ((congrArg (fun (h : M) => (d3 h)) (e135 x1)) : (d3 (d3 (d3 (d3 x1)))) = (d3 (d2 (d2 x1))))).trans ((e91 (d2 x1)) : (d3 (d2 (d2 x1))) = (d2 x1)))
  have e149 : ∀ (x0 x1 : M), (d2 x0) = x1 := fun x0 x1 => (((e148 (d3 x1) x0).symm : (d2 x0) = (d2 (d3 x1))).trans ((e90 x1) : (d2 (d3 x1)) = x1))
  intro ua ub
  exact (e149 ua ua).symm.trans (e149 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x2 x0)) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

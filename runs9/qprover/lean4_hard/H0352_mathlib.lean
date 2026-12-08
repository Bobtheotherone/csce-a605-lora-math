import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 x0)) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 (op x2 x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 (op x2 x1)) (op x0 x0)))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op c900 (op (op c900 c900) (op (op c900 (op c910 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op c900 (op (op c900 c900) (op h (op c900 c900))))) s2_4) : (op c900 (op (op c900 c900) (op (op c900 (op c910 c900)) (op c900 c900)))) = (op c900 (op (op c900 c900) (op (op c901 (op c910 c901)) (op c900 c900)))))).trans ((s2_3 c900 c901 c910) : (op c900 (op (op c900 c900) (op (op c901 (op c910 c901)) (op c900 c900)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 (op x2 x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 (op x2 x1)) (op x0 x0)))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x0 x3) (op x2 (op x0 x3))) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h (op x2 h)) (op x0 x0))), (e4 x0 h x2)⟩) (op (op x0 x0) (op (op (op x0 x3) (op x2 (op x0 x3))) (op x0 x0))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op x0 (op x0 x0)) (op x1 x1))) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x0 (op x0 x0)) (op x1 x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x0 x0) (op (op x1 (op x1 x1)) (op x0 x0))))).trans ((e4 x0 x1 x1) : (op x0 (op (op x0 x0) (op (op x1 (op x1 x1)) (op x0 x0)))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e10 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x0) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x0)))).trans ((e9 x0 (op x0 x1) x1) : (op (op x0 x0) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x0))) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x0 x0) x3)) (op x2 (op x0 (op (op x0 x0) x3)))) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) h))) (fun (h : M) => ⟨(op (op h (op x2 h)) (op x0 x0)), (e4 x0 h x2)⟩) (op (op (op x0 (op (op x0 x0) x3)) (op x2 (op x0 (op (op x0 x0) x3)))) (op x0 x0)) x3 (e4 x0 (op x0 (op (op x0 x0) x3)) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x0)) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (op x1 x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (d2 (op x0 (op (op x0 x0) x1)) x0) = x1 := fun x0 x1 => (((e16 (op x0 (op (op x0 x0) x1)) x0) : (d2 (op x0 (op (op x0 x0) x1)) x0) = (op (op (op x0 (op (op x0 x0) x1)) (op (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1)))) (op x0 x0))).trans ((e15 x0 (op x0 (op (op x0 x0) x1)) x1) : (op (op (op x0 (op (op x0 x0) x1)) (op (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1)))) (op x0 x0)) = x1))
  have e31 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = (d1 x1 (i1 x1 x0)) := fun x0 x1 => (((e13 (i1 x1 x0) (op x0 (i1 x1 x0))).symm : (op x0 (i1 x1 x0)) = (d1 (op (i1 x1 x0) (op x0 (i1 x1 x0))) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x0))) (e5 x1 x0)) : (d1 (op (i1 x1 x0) (op x0 (i1 x1 x0))) (i1 x1 x0)) = (d1 x1 (i1 x1 x0))))
  have e39 : ∀ (x0 x2 : M), (op x0 (op (op x0 x0) (d2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op x0 (op (op x0 x0) h)), (e19 x0 h)⟩) (op x0 (op (op x0 x0) (d2 x2 x0))) x2 (e19 x0 (d2 x2 x0))
  obtain ⟨d3, e40⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) x1)) = (d3 x1 x0) := fun x0 x1 => ((e40 x1 x0).symm : (op x0 (op (op x0 x0) x1)) = (d3 x1 x0))
  have e42 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e40 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op x1 (op (op x1 x1) x0)) x1)).trans ((e19 x1 x0) : (d2 (op x1 (op (op x1 x1) x0)) x1) = x0))
  have e43 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e40 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op x1 (op (op x1 x1) (d2 x0 x1)))).trans ((e39 x1 x0) : (op x1 (op (op x1 x1) (d2 x0 x1))) = x0))
  have e44 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 x2)) = (d2 x0 x2) := fun x0 x1 x2 => (((e19 x2 (op (op x0 (op x1 x0)) (op x2 x2))).symm : (op (op x0 (op x1 x0)) (op x2 x2)) = (d2 (op x2 (op (op x2 x2) (op (op x0 (op x1 x0)) (op x2 x2)))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e4 x2 x0 x1)) : (d2 (op x2 (op (op x2 x2) (op (op x0 (op x1 x0)) (op x2 x2)))) x2) = (d2 x0 x2)))
  have e53 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 (d3 x1 x0) x0) := fun x0 x1 => (((e13 x0 (op (op x0 x0) x1)).symm : (op (op x0 x0) x1) = (d1 (op x0 (op (op x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e41 x0 x1)) : (d1 (op x0 (op (op x0 x0) x1)) x0) = (d1 (d3 x1 x0) x0)))
  have e82 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (d2 (i1 x0 x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e5 x0 x2).symm) : (op x0 (op x1 x1)) = (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (op x1 x1))).trans ((e44 (i1 x0 x2) x2 x1) : (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (op x1 x1)) = (d2 (i1 x0 x2) x1)))
  have e91 : ∀ (x0 x1 : M), (i1 (d2 (i1 x0 x1) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e82 x0 x0 x1).symm) : (i1 (d2 (i1 x0 x1) x0) x0) = (i1 (op x0 (op x0 x0)) x0)).trans ((e6 x0 x0) : (i1 (op x0 (op x0 x0)) x0) = x0))
  have e93 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (d2 (i1 x1 x2) x0) x1) := fun x0 x1 x2 => (((e13 x1 (op x0 x0)).symm : (op x0 x0) = (d1 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e82 x1 x0 x2)) : (d1 (op x1 (op x0 x0)) x1) = (d1 (d2 (i1 x1 x2) x0) x1)))
  have e94 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (d3 (op x0 (op x2 x2)) x2) := fun x0 x1 x2 => (((e43 (i1 x0 x1) x2).symm : (i1 x0 x1) = (d3 (d2 (i1 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e82 x0 x2 x1).symm) : (d3 (d2 (i1 x0 x1) x2) x2) = (d3 (op x0 (op x2 x2)) x2)))
  have e158 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => ((((e94 (op x0 (op x1 x0)) x2 x0) : (i1 (op x0 (op x1 x0)) x2) = (d3 (op (op x0 (op x1 x0)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e44 x0 x1 x0)) : (d3 (op (op x0 (op x1 x0)) (op x0 x0)) x0) = (d3 (d2 x0 x0) x0))).trans ((e43 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e193 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2) (op x1 (i1 x3 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op h (op x1 h)), (e158 h x1 x2)⟩) (op (i1 x3 x2) (op x1 (i1 x3 x2))) x3 (e158 (i1 x3 x2) x1 x2)
  obtain ⟨d4, e194⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e196 : ∀ (x0 x1 : M), (i1 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e194 x0)) : (i1 (d4 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e158 x0 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e197 : ∀ (x0 x1 : M), (d4 (i1 x0 x1)) = x0 := fun x0 x1 => (((e194 (i1 x0 x1)) : (d4 (i1 x0 x1)) = (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e193 (i1 x0 x1) x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1))) = x0))
  have e201 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 h)) (e158 x1 x2 x0).symm) : (op x0 x1) = (op x0 (i1 (op x1 (op x2 x1)) x0))).trans ((e31 x0 (op x1 (op x2 x1))) : (op x0 (i1 (op x1 (op x2 x1)) x0)) = (d1 (op x1 (op x2 x1)) (i1 (op x1 (op x2 x1)) x0)))).trans ((congrArg (fun (h : M) => (d1 (op x1 (op x2 x1)) h)) (e158 x1 x2 x0)) : (d1 (op x1 (op x2 x1)) (i1 (op x1 (op x2 x1)) x0)) = (d1 (op x1 (op x2 x1)) x1))).trans ((e13 x1 (op x2 x1)) : (d1 (op x1 (op x2 x1)) x1) = (op x2 x1)))
  have e210 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d4 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e196 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (i1 (d4 x0) x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 (i1 (d4 x0) x1)))) (e196 x0 x1).symm) : (op x0 (op x1 (i1 (d4 x0) x1))) = (op (i1 (d4 x0) x1) (op x1 (i1 (d4 x0) x1))))).trans ((e5 (d4 x0) x1) : (op (i1 (d4 x0) x1) (op x1 (i1 (d4 x0) x1))) = (d4 x0)))
  have e221 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = (d4 x0) := fun x0 x1 => (((e197 (d2 (i1 x0 x1) x0) x0).symm : (d2 (i1 x0 x1) x0) = (d4 (i1 (d2 (i1 x0 x1) x0) x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e91 x0 x1)) : (d4 (i1 (d2 (i1 x0 x1) x0) x0)) = (d4 x0)))
  have e249 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e201 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e12 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e295 : ∀ (x0 x1 : M), (d3 x0 x1) = (d4 x0) := fun x0 x1 => ((((e249 x0 (d3 x0 x1) x1).symm : (d3 x0 x1) = (op x0 (d1 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e53 x1 x0).symm) : (op x0 (d1 (d3 x0 x1) x1)) = (op x0 (op (op x1 x1) x0)))).trans ((e210 x0 (op x1 x1)) : (op x0 (op (op x1 x1) x0)) = (d4 x0)))
  have e296 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 x1) x2) = (d4 x2) := fun x0 x1 x2 => ((((e249 x2 (d2 (i1 x0 x1) x2) x0).symm : (d2 (i1 x0 x1) x2) = (op x2 (d1 (d2 (i1 x0 x1) x2) x0))).trans ((congrArg (fun (h : M) => (op x2 h)) (e93 x2 x0 x1).symm) : (op x2 (d1 (d2 (i1 x0 x1) x2) x0)) = (op x2 (op x2 x2)))).trans ((e210 x2 x2) : (op x2 (op x2 x2)) = (d4 x2)))
  have e300 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e295 x0 x1).symm) : (d2 (d4 x0) x1) = (d2 (d3 x0 x1) x1)).trans ((e42 x0 x1) : (d2 (d3 x0 x1) x1) = x0))
  have e301 : ∀ (x1 x2 : M), (d4 (d2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d4 h), (e300 h x1)⟩) (d4 (d2 x2 x1)) x2 (e300 (d2 x2 x1) x1)
  have e302 : ∀ (x0 x1 : M), (d4 (d2 x0 x1)) = x0 := fun x0 x1 => ((e301 x1 x0) : (d4 (d2 x0 x1)) = x0)
  have e338 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 (d4 x0)) := fun x0 x1 => (((e302 (i1 x0 x1) x0).symm : (i1 x0 x1) = (d4 (d2 (i1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e221 x0 x1)) : (d4 (d2 (i1 x0 x1) x0)) = (d4 (d4 x0))))
  have e342 : ∀ (x0 : M), (d4 (d4 (d4 x0))) = x0 := fun x0 => (((e338 (d4 x0) x0).symm : (d4 (d4 (d4 x0))) = (i1 (d4 x0) x0)).trans ((e196 x0 x0) : (i1 (d4 x0) x0) = x0))
  have e344 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 (d4 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e342 x0).symm) : (d2 x0 x1) = (d2 (d4 (d4 (d4 x0))) x1)).trans ((e300 (d4 (d4 x0)) x1) : (d2 (d4 (d4 (d4 x0))) x1) = (d4 (d4 x0))))
  have e366 : ∀ (x0 x1 : M), (d4 x0) = (d4 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (d4 h)) (e342 x0).symm) : (d4 x0) = (d4 (d4 (d4 (d4 x0))))).trans ((e344 (d4 (d4 x0)) x1).symm : (d4 (d4 (d4 (d4 x0)))) = (d2 (d4 (d4 x0)) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e338 x0 x0).symm) : (d2 (d4 (d4 x0)) x1) = (d2 (i1 x0 x0) x1))).trans ((e296 x0 x0 x1) : (d2 (i1 x0 x0) x1) = (d4 x1)))
  have e367 : ∀ (x0 x1 : M), (d4 x0) = x1 := fun x0 x1 => (((e366 (d4 (d4 x1)) x0).symm : (d4 x0) = (d4 (d4 (d4 x1)))).trans ((e342 x1) : (d4 (d4 (d4 x1))) = x1))
  intro ua ub
  exact (e367 ua ua).symm.trans (e367 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op x2 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

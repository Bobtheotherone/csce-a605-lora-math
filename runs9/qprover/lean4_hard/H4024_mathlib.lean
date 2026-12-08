import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 (op x0 x0))) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op x2 x2))) x0) = x2)
    have s2_4 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 (op c900 c900)) c900) (op c900 (op c900 c900))) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 (op c900 c900)) c900) h) c900)) s2_4) : (op (op (op (op c900 (op c900 c900)) c900) (op c900 (op c900 c900))) c900) = (op (op (op (op c900 (op c900 c900)) c900) (op c901 (op c901 c901))) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op c900 (op c900 c900)) c900) (op c901 (op c901 c901))) c900) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 (op x0 x0))) = x0 := fun x0 => j2 (i1 (op x0 (op x0 x0))) x0 (e2 (op x0 (op x0 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op x2 x2))) x0) = x2)
  have e8 : ∀ (x0 : M), (i1 (op x0 (op x0 x0))) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 (op x0 x0))) = x0)
  have e11 : ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(op h (op h h)), (e8 h)⟩) (op (i1 x1) (op (i1 x1) (i1 x1))) x1 (e8 (i1 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e12 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e14 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e12 x0)) : (i1 (d1 x0)) = (i1 (op x0 (op x0 x0)))).trans ((e8 x0) : (i1 (op x0 (op x0 x0))) = x0))
  have e15 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => (((e12 (i1 x0)) : (d1 (i1 x0)) = (op (i1 x0) (op (i1 x0) (i1 x0)))).trans ((e11 x0) : (op (i1 x0) (op (i1 x0) (i1 x0))) = x0))
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (op x0 (op x0 x1)) x0) = (d2 x0 x1))
  have e27 : ∀ (x0 : M), (op (d1 x0) x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e13 x0).symm) : (op (d1 x0) x0) = (op (op x0 (op x0 x0)) x0)).trans ((e20 x0 x0) : (op (op x0 (op x0 x0)) x0) = (d2 x0 x0)))
  have e28 : ∀ (x0 : M), (op (op x0 (d1 x0)) x0) = (d2 x0 (op x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e13 x0).symm) : (op (op x0 (d1 x0)) x0) = (op (op x0 (op x0 (op x0 x0))) x0)).trans ((e20 x0 (op x0 x0)) : (op (op x0 (op x0 (op x0 x0))) x0) = (d2 x0 (op x0 x0))))
  have e34 : ∀ (x0 : M), (d2 (i1 x0) (op (i1 x0) (i1 x0))) = (op (op (i1 x0) x0) (i1 x0)) := fun x0 => (((e28 (i1 x0)).symm : (d2 (i1 x0) (op (i1 x0) (i1 x0))) = (op (op (i1 x0) (d1 (i1 x0))) (i1 x0))).trans ((congrArg (fun (h : M) => (op (op (i1 x0) h) (i1 x0))) (e15 x0)) : (op (op (i1 x0) (d1 (i1 x0))) (i1 x0)) = (op (op (i1 x0) x0) (i1 x0))))
  have e37 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) (d1 x2)) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d2 x0 x1) h) x0)) (e13 x2).symm) : (op (op (d2 x0 x1) (d1 x2)) x0) = (op (op (d2 x0 x1) (op x2 (op x2 x2))) x0)).trans ((congrArg (fun (h : M) => (op (op h (op x2 (op x2 x2))) x0)) (e20 x0 x1).symm) : (op (op (d2 x0 x1) (op x2 (op x2 x2))) x0) = (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op x2 x2))) x0))).trans ((e6 x0 x1 x2) : (op (op (op (op x0 (op x0 x1)) x0) (op x2 (op x2 x2))) x0) = x2))
  have e38 : ∀ (x0 x1 x3 : M), (op (d2 x0 x1) (d1 (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (d2 x0 x1) (d1 h)), (e37 x0 x1 h)⟩) (op (d2 x0 x1) (d1 (op x3 x0))) x3 (e37 x0 x1 (op x3 x0))
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x1 x0) (d1 x0)) := ⟨fun x0 x1 => (op (d2 x1 x0) (d1 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (d2 x0 x1) (d1 x1)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op (d2 x0 x1) (d1 x1)) = (d3 x1 x0))
  have e41 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e39 x0 x1)) : (op (d3 x0 x1) x1) = (op (op (d2 x1 x0) (d1 x0)) x1)).trans ((e37 x1 x0 x0) : (op (op (d2 x1 x0) (d1 x0)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e39 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (d2 x1 (op x0 x1)) (d1 (op x0 x1)))).trans ((e38 x1 (op x0 x1) x0) : (op (d2 x1 (op x0 x1)) (d1 (op x0 x1))) = x0))
  have e43 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (d1 (op x2 x0))) = x2 := fun x0 x1 x2 => ((e38 x0 x1 x2) : (op (d2 x0 x1) (d1 (op x2 x0))) = x2)
  have e54 : ∀ (x0 : M), (d3 (d1 x0) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e13 x0).symm) : (d3 (d1 x0) (op x0 x0)) = (d3 (op x0 (op x0 x0)) (op x0 x0))).trans ((e42 x0 (op x0 x0)) : (d3 (op x0 (op x0 x0)) (op x0 x0)) = x0))
  have e56 : ∀ (x0 : M), (d3 (d2 x0 x0) x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e27 x0).symm) : (d3 (d2 x0 x0) x0) = (d3 (op (d1 x0) x0) x0)).trans ((e42 (d1 x0) x0) : (d3 (op (d1 x0) x0) x0) = (d1 x0)))
  have e59 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (d1 x2)) = (d3 x2 x0) := fun x0 x1 x2 => (((e42 (op (d2 x0 x1) (d1 x2)) x0).symm : (op (d2 x0 x1) (d1 x2)) = (d3 (op (op (d2 x0 x1) (d1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e37 x0 x1 x2)) : (d3 (op (op (d2 x0 x1) (d1 x2)) x0) x0) = (d3 x2 x0)))
  have e65 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) (d1 x0)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d1 x0))) (e40 x1 x0).symm) : (d3 (d3 x0 x1) (d1 x0)) = (d3 (op (d2 x1 x0) (d1 x0)) (d1 x0))).trans ((e42 (d2 x1 x0) (d1 x0)) : (d3 (op (d2 x1 x0) (d1 x0)) (d1 x0)) = (d2 x1 x0)))
  have e77 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d3 x2 (d1 (op x2 x0))) := fun x0 x1 x2 => (((e42 (d2 x0 x1) (d1 (op x2 x0))).symm : (d2 x0 x1) = (d3 (op (d2 x0 x1) (d1 (op x2 x0))) (d1 (op x2 x0)))).trans ((congrArg (fun (h : M) => (d3 h (d1 (op x2 x0)))) (e43 x0 x1 x2)) : (d3 (op (d2 x0 x1) (d1 (op x2 x0))) (d1 (op x2 x0))) = (d3 x2 (d1 (op x2 x0)))))
  have e140 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e65 x1 x0).symm : (d2 x0 x1) = (d3 (d3 x1 x0) (d1 x1))).trans ((congrArg (fun (h : M) => (d3 (d3 x1 x0) (d1 h))) (e41 x1 x0).symm) : (d3 (d3 x1 x0) (d1 x1)) = (d3 (d3 x1 x0) (d1 (op (d3 x1 x0) x0))))).trans ((e77 x0 x2 (d3 x1 x0)).symm : (d3 (d3 x1 x0) (d1 (op (d3 x1 x0) x0))) = (d2 x0 x2)))
  have e152 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0)) (e140 x0 x0 x1).symm) : (d3 (d2 x0 x1) x0) = (d3 (d2 x0 x0) x0)).trans ((e56 x0) : (d3 (d2 x0 x0) x0) = (d1 x0)))
  have e160 : ∀ (x0 : M), (op (i1 x0) x0) = x0 := fun x0 => (((((e42 (op (i1 x0) x0) (i1 x0)).symm : (op (i1 x0) x0) = (d3 (op (op (i1 x0) x0) (i1 x0)) (i1 x0))).trans ((congrArg (fun (h : M) => (d3 h (i1 x0))) (e34 x0).symm) : (d3 (op (op (i1 x0) x0) (i1 x0)) (i1 x0)) = (d3 (d2 (i1 x0) (op (i1 x0) (i1 x0))) (i1 x0)))).trans ((e152 (i1 x0) (op (i1 x0) (i1 x0))) : (d3 (d2 (i1 x0) (op (i1 x0) (i1 x0))) (i1 x0)) = (d1 (i1 x0)))).trans ((e15 x0) : (d1 (i1 x0)) = x0))
  have e163 : ∀ (x0 : M), (op x0 (d1 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (d1 x0))) (e14 x0).symm) : (op x0 (d1 x0)) = (op (i1 (d1 x0)) (d1 x0))).trans ((e160 (d1 x0)) : (op (i1 (d1 x0)) (d1 x0)) = (d1 x0)))
  have e165 : ∀ (x0 : M), (d3 x0 x0) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e160 x0).symm) : (d3 x0 x0) = (d3 (op (i1 x0) x0) x0)).trans ((e42 (i1 x0) x0) : (d3 (op (i1 x0) x0) x0) = (i1 x0)))
  have e172 : ∀ (x0 x1 : M), (d1 (d2 x0 x1)) = (d1 x0) := fun x0 x1 => ((((e163 (d2 x0 x1)).symm : (d1 (d2 x0 x1)) = (op (d2 x0 x1) (d1 (d2 x0 x1)))).trans ((e59 x0 x1 (d2 x0 x1)) : (op (d2 x0 x1) (d1 (d2 x0 x1))) = (d3 (d2 x0 x1) x0))).trans ((e152 x0 x1) : (d3 (d2 x0 x1) x0) = (d1 x0)))
  have e174 : ∀ (x0 x1 : M), (d2 x0 x1) = x0 := fun x0 x1 => ((((e14 (d2 x0 x1)).symm : (d2 x0 x1) = (i1 (d1 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (i1 h)) (e172 x0 x1)) : (i1 (d1 (d2 x0 x1))) = (i1 (d1 x0)))).trans ((e14 x0) : (i1 (d1 x0)) = x0))
  have e183 : ∀ (x0 : M), (i1 x0) = (d1 x0) := fun x0 => ((((((e165 x0).symm : (i1 x0) = (d3 x0 x0)).trans ((e59 x0 x0 x0).symm : (d3 x0 x0) = (op (d2 x0 x0) (d1 x0)))).trans ((congrArg (fun (h : M) => (op (d2 x0 x0) h)) (e172 x0 x0).symm) : (op (d2 x0 x0) (d1 x0)) = (op (d2 x0 x0) (d1 (d2 x0 x0))))).trans ((e163 (d2 x0 x0)) : (op (d2 x0 x0) (d1 (d2 x0 x0))) = (d1 (d2 x0 x0)))).trans ((e172 x0 x0) : (d1 (d2 x0 x0)) = (d1 x0)))
  have e184 : ∀ (x0 : M), (d1 (d1 x0)) = x0 := fun x0 => (((e183 (d1 x0)).symm : (d1 (d1 x0)) = (i1 (d1 x0))).trans ((e14 x0) : (i1 (d1 x0)) = x0))
  have e188 : ∀ (x0 x1 : M), (d3 (d3 (d1 x0) x1) x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 (d3 (d1 x0) x1) h)) (e184 x0).symm) : (d3 (d3 (d1 x0) x1) x0) = (d3 (d3 (d1 x0) x1) (d1 (d1 x0)))).trans ((e65 (d1 x0) x1) : (d3 (d3 (d1 x0) x1) (d1 (d1 x0))) = (d2 x1 (d1 x0)))).trans ((e174 x1 (d1 x0)) : (d2 x1 (d1 x0)) = x1))
  have e193 : ∀ (x0 : M), (op x0 x0) = (d1 x0) := fun x0 => (((((e188 x0 (op x0 x0)).symm : (op x0 x0) = (d3 (d3 (d1 x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e54 x0)) : (d3 (d3 (d1 x0) (op x0 x0)) x0) = (d3 x0 x0))).trans ((e165 x0) : (d3 x0 x0) = (i1 x0))).trans ((e183 x0) : (i1 x0) = (d1 x0)))
  have e200 : ∀ (x0 : M), (d3 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e193 x0).symm) : (d3 (d1 x0) x0) = (d3 (op x0 x0) x0)).trans ((e42 x0 x0) : (d3 (op x0 x0) x0) = x0))
  have e201 : ∀ (x0 : M), (d1 x0) = x0 := fun x0 => (((((((e183 x0).symm : (d1 x0) = (i1 x0)).trans ((e165 x0).symm : (i1 x0) = (d3 x0 x0))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e184 x0).symm) : (d3 x0 x0) = (d3 x0 (d1 (d1 x0))))).trans ((congrArg (fun (h : M) => (d3 h (d1 (d1 x0)))) (e200 x0).symm) : (d3 x0 (d1 (d1 x0))) = (d3 (d3 (d1 x0) x0) (d1 (d1 x0))))).trans ((e65 (d1 x0) x0) : (d3 (d3 (d1 x0) x0) (d1 (d1 x0))) = (d2 x0 (d1 x0)))).trans ((e174 x0 (d1 x0)) : (d2 x0 (d1 x0)) = x0))
  have e203 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d3 h x1) x0)) (e201 x0).symm) : (d3 (d3 x0 x1) x0) = (d3 (d3 (d1 x0) x1) x0)).trans ((e188 x0 x1) : (d3 (d3 (d1 x0) x1) x0) = x1))
  have e204 : ∀ (x0 x2 : M), (d3 x0 (d3 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(d3 x0 h), (e203 x0 h)⟩) (d3 x0 (d3 x2 x0)) x2 (e203 x0 (d3 x2 x0))
  have e205 : ∀ (x0 x1 : M), (d3 x0 (d3 x1 x0)) = x1 := fun x0 x1 => ((e204 x0 x1) : (d3 x0 (d3 x1 x0)) = x1)
  have e206 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e203 x1 x0).symm) : (op x0 x1) = (op (d3 (d3 x1 x0) x1) x1)).trans ((e41 (d3 x1 x0) x1) : (op (d3 (d3 x1 x0) x1) x1) = (d3 x1 x0)))
  have e210 : ∀ (x0 x1 : M), (d3 x0 x1) = x1 := fun x0 x1 => (((((((e205 x1 (d3 x0 x1)).symm : (d3 x0 x1) = (d3 x1 (d3 (d3 x0 x1) x1))).trans ((e206 (d3 (d3 x0 x1) x1) x1).symm : (d3 x1 (d3 (d3 x0 x1) x1)) = (op (d3 (d3 x0 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e206 x1 (d3 x0 x1)).symm) : (op (d3 (d3 x0 x1) x1) x1) = (op (op x1 (d3 x0 x1)) x1))).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e206 x1 x0).symm) : (op (op x1 (d3 x0 x1)) x1) = (op (op x1 (op x1 x0)) x1))).trans ((e20 x1 x0) : (op (op x1 (op x1 x0)) x1) = (d2 x1 x0))).trans ((e174 x1 x0) : (d2 x1 x0) = x1))
  have e211 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e210 x1 x0).symm : x0 = (d3 x1 x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e210 x0 x1).symm) : (d3 x1 x0) = (d3 (d3 x0 x1) x0))).trans ((e203 x0 x1) : (d3 (d3 x0 x1) x0) = x1))
  intro ua ub
  exact (e211 ua ua).symm.trans (e211 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

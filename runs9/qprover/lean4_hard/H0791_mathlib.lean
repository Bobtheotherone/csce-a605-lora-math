import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x2 x0)) (op x1 (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x2 x0)) (op x1 (op x1 x1)))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0)))) = x1)
    have s2_4 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op (op c900 (op c900 c900)) (op c900 (op c900 c900))))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 (op c900 c900))))) s2_4) : (op c900 (op (op c900 (op c900 c900)) (op c900 (op c900 c900)))) = (op c900 (op (op c901 (op c901 c901)) (op c900 (op c900 c900)))))).trans ((s2_3 c900 c901 c901) : (op c900 (op (op c901 (op c901 c901)) (op c900 (op c900 c900)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 (op x0 x0))) = x0 := fun x0 => j2 (i1 (op x0 (op x0 x0))) x0 (e2 (op x0 (op x0 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0)))) = x1)
  have e8 : ∀ (x0 : M), (i1 (op x0 (op x0 x0))) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 (op x0 x0))) = x0)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e12 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e14 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e12 x0)) : (i1 (d1 x0)) = (i1 (op x0 (op x0 x0)))).trans ((e8 x0) : (i1 (op x0 (op x0 x0))) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (d1 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x2 x1)) h))) (e13 x0).symm) : (op x0 (op (op x1 (op x2 x1)) (d1 x0))) = (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0))))).trans ((e6 x0 x1 x2) : (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0)))) = x1))
  have e25 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x2 (op x0 x3))) (d1 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x2 h)) (d1 x0)), (e24 x0 h x2)⟩) (op (op (op x0 x3) (op x2 (op x0 x3))) (d1 x0)) x3 (e24 x0 (op x0 x3) x2)
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x0)) (d1 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (d1 x1)), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e26 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x1 (op x1 x1)) (d1 x0)))).trans ((e24 x0 x1 x1) : (op x0 (op (op x1 (op x1 x1)) (d1 x0))) = x1))
  have e29 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e26 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (d1 x0))).trans ((e25 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (d1 x0)) = x1))
  have e30 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 (op x0 x1))) (d1 x0)) = x1 := fun x0 x1 x2 => ((e25 x0 x2 x1) : (op (op (op x0 x1) (op x2 (op x0 x1))) (d1 x0)) = x1)
  obtain ⟨d3, e32⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e33 : ∀ (x0 : M), (d1 x0) = (d3 x0) := fun x0 => (((e13 x0).symm : (d1 x0) = (op x0 (op x0 x0))).trans ((e32 x0).symm : (op x0 (op x0 x0)) = (d3 x0)))
  have e34 : ∀ (x0 x1 : M), (op x0 (op (d3 x1) (d1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (d1 x0)))) (e32 x1)) : (op x0 (op (d3 x1) (d1 x0))) = (op x0 (op (op x1 (op x1 x1)) (d1 x0)))).trans ((e24 x0 x1 x1) : (op x0 (op (op x1 (op x1 x1)) (d1 x0))) = x1))
  have e51 : ∀ (x0 x1 : M), (op x0 (op (d3 x1) (d3 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (d3 x1) h))) (e33 x0).symm) : (op x0 (op (d3 x1) (d3 x0))) = (op x0 (op (d3 x1) (d1 x0)))).trans ((e34 x0 x1) : (op x0 (op (d3 x1) (d1 x0))) = x1))
  have e54 : ∀ (x0 x2 : M), (d3 (op x0 (op x2 (d3 x0)))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op h (d3 x0)))) (fun (h : M) => ⟨(d3 h), (e51 x0 h)⟩) (d3 (op x0 (op x2 (d3 x0)))) x2 (e51 x0 (op x0 (op x2 (d3 x0))))
  have e55 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 (d3 x0)))) = x1 := fun x0 x1 => ((e54 x0 x1) : (d3 (op x0 (op x1 (d3 x0)))) = x1)
  have e57 : ∀ (x0 x1 : M), (op (d3 x0) (d3 x1)) = (d2 x0 x1) := fun x0 x1 => (((e29 x1 (op (d3 x0) (d3 x1))).symm : (op (d3 x0) (d3 x1)) = (d2 (op x1 (op (d3 x0) (d3 x1))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e51 x1 x0)) : (d2 (op x1 (op (d3 x0) (d3 x1))) x1) = (d2 x0 x1)))
  have e58 : ∀ (x0 : M), (i1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e33 x0).symm) : (i1 (d3 x0)) = (i1 (d1 x0))).trans ((e14 x0) : (i1 (d1 x0)) = x0))
  have e59 : ∀ (x1 : M), (d3 (i1 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(d3 h), (e58 h)⟩) (d3 (i1 x1)) x1 (e58 (i1 x1))
  have e60 : ∀ (x0 : M), (d3 (i1 x0)) = x0 := fun x0 => ((e59 x0) : (d3 (i1 x0)) = x0)
  have e63 : ∀ (x0 x1 : M), (op x0 (op x1 (d3 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (d3 x0)))) (e60 x1).symm) : (op x0 (op x1 (d3 x0))) = (op x0 (op (d3 (i1 x1)) (d3 x0)))).trans ((e51 x0 (i1 x1)) : (op x0 (op (d3 (i1 x1)) (d3 x0))) = (i1 x1)))
  have e74 : ∀ (x0 x1 : M), (d3 (op (i1 x0) (op x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op (i1 x0) (op x1 h)))) (e60 x0).symm) : (d3 (op (i1 x0) (op x1 x0))) = (d3 (op (i1 x0) (op x1 (d3 (i1 x0)))))).trans ((e55 (i1 x0) x1) : (d3 (op (i1 x0) (op x1 (d3 (i1 x0))))) = x1))
  have e84 : ∀ (x0 x1 : M), (op x0 (d3 x1)) = (d2 (i1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x1))) (e60 x0).symm) : (op x0 (d3 x1)) = (op (d3 (i1 x0)) (d3 x1))).trans ((e57 (i1 x0) x1) : (op (d3 (i1 x0)) (d3 x1)) = (d2 (i1 x0) x1)))
  have e89 : ∀ (x0 x1 : M), (op (i1 x0) (op x1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i1 x0) (op x1 h))) (e60 x0).symm) : (op (i1 x0) (op x1 x0)) = (op (i1 x0) (op x1 (d3 (i1 x0))))).trans ((e63 (i1 x0) x1) : (op (i1 x0) (op x1 (d3 (i1 x0)))) = (i1 x1)))
  have e105 : ∀ (x0 x1 : M), (d3 (op (i1 (d2 x0 x1)) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op (i1 (d2 x0 x1)) h))) (e28 x1 x0).symm) : (d3 (op (i1 (d2 x0 x1)) x0)) = (d3 (op (i1 (d2 x0 x1)) (op x1 (d2 x0 x1))))).trans ((e74 (d2 x0 x1) x1) : (d3 (op (i1 (d2 x0 x1)) (op x1 (d2 x0 x1)))) = x1))
  obtain ⟨d4, e142⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (i1 (d2 x0 x0)) x0) := ⟨fun x0 => (op (i1 (d2 x0 x0)) x0), fun x0 => rfl⟩
  have e144 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e142 x0)) : (d3 (d4 x0)) = (d3 (op (i1 (d2 x0 x0)) x0))).trans ((e105 x0 x0) : (d3 (op (i1 (d2 x0 x0)) x0)) = x0))
  have e155 : ∀ (x0 : M), (i1 x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e144 x0).symm) : (i1 x0) = (i1 (d3 (d4 x0)))).trans ((e58 (d4 x0)) : (i1 (d3 (d4 x0))) = (d4 x0)))
  have e167 : ∀ (x0 x1 : M), (op (d4 x0) (op x1 x0)) = (d4 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x1 x0))) (e155 x0).symm) : (op (d4 x0) (op x1 x0)) = (op (i1 x0) (op x1 x0))).trans ((e89 x0 x1) : (op (i1 x0) (op x1 x0)) = (i1 x1))).trans ((e155 x1) : (i1 x1) = (d4 x1)))
  have e171 : ∀ (x0 x1 : M), (op (d4 (d2 x0 x1)) x0) = (d4 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 (d2 x0 x1)) h)) (e28 x1 x0).symm) : (op (d4 (d2 x0 x1)) x0) = (op (d4 (d2 x0 x1)) (op x1 (d2 x0 x1)))).trans ((e167 (d2 x0 x1) x1) : (op (d4 (d2 x0 x1)) (op x1 (d2 x0 x1))) = (d4 x1)))
  have e207 : ∀ (x0 x1 x2 : M), (d2 (d4 (op (op x0 x1) (op x2 (op x0 x1)))) x0) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d2 h x0)) (e155 (op (op x0 x1) (op x2 (op x0 x1)))).symm) : (d2 (d4 (op (op x0 x1) (op x2 (op x0 x1)))) x0) = (d2 (i1 (op (op x0 x1) (op x2 (op x0 x1)))) x0)).trans ((e84 (op (op x0 x1) (op x2 (op x0 x1))) x0).symm : (d2 (i1 (op (op x0 x1) (op x2 (op x0 x1)))) x0) = (op (op (op x0 x1) (op x2 (op x0 x1))) (d3 x0)))).trans ((congrArg (fun (h : M) => (op (op (op x0 x1) (op x2 (op x0 x1))) h)) (e33 x0).symm) : (op (op (op x0 x1) (op x2 (op x0 x1))) (d3 x0)) = (op (op (op x0 x1) (op x2 (op x0 x1))) (d1 x0)))).trans ((e30 x0 x1 x2) : (op (op (op x0 x1) (op x2 (op x0 x1))) (d1 x0)) = x1))
  have e208 : ∀ (x0 x2 x3 : M), (d4 (op (op x0 (d2 x3 x0)) (op x2 (op x0 (d2 x3 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(d4 (op (op x0 h) (op x2 (op x0 h)))), (e207 x0 h x2)⟩) (d4 (op (op x0 (d2 x3 x0)) (op x2 (op x0 (d2 x3 x0))))) x3 (e207 x0 (d2 x3 x0) x2)
  obtain ⟨d5, e209⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d4 (op (op x1 x0) (op x0 (op x1 x0)))) := ⟨fun x0 x1 => (d4 (op (op x1 x0) (op x0 (op x1 x0)))), fun x0 x1 => rfl⟩
  have e211 : ∀ (x0 x1 : M), (d2 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e209 x0 x1)) : (d2 (d5 x0 x1) x1) = (d2 (d4 (op (op x1 x0) (op x0 (op x1 x0)))) x1)).trans ((e207 x1 x0 x0) : (d2 (d4 (op (op x1 x0) (op x0 (op x1 x0)))) x1) = x0))
  have e212 : ∀ (x0 x1 : M), (d5 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e209 (d2 x0 x1) x1) : (d5 (d2 x0 x1) x1) = (d4 (op (op x1 (d2 x0 x1)) (op (d2 x0 x1) (op x1 (d2 x0 x1)))))).trans ((e208 x1 (d2 x0 x1) x0) : (d4 (op (op x1 (d2 x0 x1)) (op (d2 x0 x1) (op x1 (d2 x0 x1))))) = x0))
  have e213 : ∀ (x0 x1 : M), (d4 (op x0 (op x1 x0))) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 (op x0 (op x1 h)))) (e28 x0 x0).symm) : (d4 (op x0 (op x1 x0))) = (d4 (op x0 (op x1 (op x0 (d2 x0 x0)))))).trans ((congrArg (fun (h : M) => (d4 (op h (op x1 (op x0 (d2 x0 x0)))))) (e28 x0 x0).symm) : (d4 (op x0 (op x1 (op x0 (d2 x0 x0))))) = (d4 (op (op x0 (d2 x0 x0)) (op x1 (op x0 (d2 x0 x0))))))).trans ((e208 x0 x1 x0) : (d4 (op (op x0 (d2 x0 x0)) (op x1 (op x0 (d2 x0 x0))))) = x0))
  have e238 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e211 x1 x0).symm) : (op x0 x1) = (op x0 (d2 (d5 x1 x0) x0))).trans ((e28 x0 (d5 x1 x0)) : (op x0 (d2 (d5 x1 x0) x0)) = (d5 x1 x0)))
  obtain ⟨d7, e266⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e268 : ∀ (x0 : M), (d4 (d7 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e266 x0)) : (d4 (d7 x0)) = (d4 (op x0 (op x0 x0)))).trans ((e213 x0 x0) : (d4 (op x0 (op x0 x0))) = x0))
  have e281 : ∀ (x0 x1 : M), (d4 (op x0 (d4 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (op x0 h))) (e171 x0 x1).symm) : (d4 (op x0 (d4 x1))) = (d4 (op x0 (op (d4 (d2 x0 x1)) x0)))).trans ((e213 x0 (d4 (d2 x0 x1))) : (d4 (op x0 (op (d4 (d2 x0 x1)) x0))) = x0))
  have e318 : ∀ (x0 x1 : M), (d4 (d5 (d4 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h)) (e238 x1 (d4 x0)).symm) : (d4 (d5 (d4 x0) x1)) = (d4 (op x1 (d4 x0)))).trans ((e281 x1 x0) : (d4 (op x1 (d4 x0))) = x1))
  have e325 : ∀ (x0 x1 : M), (d4 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (d5 h x1))) (e268 x0).symm) : (d4 (d5 x0 x1)) = (d4 (d5 (d4 (d7 x0)) x1))).trans ((e318 (d7 x0) x1) : (d4 (d5 (d4 (d7 x0)) x1)) = x1))
  have e335 : ∀ (x0 x1 : M), (d4 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h)) (e212 x0 x1).symm) : (d4 x0) = (d4 (d5 (d2 x0 x1) x1))).trans ((e325 (d2 x0 x1) x1) : (d4 (d5 (d2 x0 x1) x1)) = x1))
  intro ua ub
  exact (e335 ua ua).symm.trans (e335 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x2 x0)) (op x1 (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

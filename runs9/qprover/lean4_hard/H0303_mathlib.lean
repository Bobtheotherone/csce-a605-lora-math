import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) x0) = x1)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 c900) c900) (op (op c900 c900) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c900) c900) h) c900)) s2_4) : (op (op (op (op c900 c900) c900) (op (op c900 c900) c900)) c900) = (op (op (op (op c900 c900) c900) (op (op c901 c901) c901)) c900))).trans ((s2_3 c900 c901 c901) : (op (op (op (op c900 c900) c900) (op (op c901 c901) c901)) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => j2 (i1 (op (op x0 x0) x0)) x0 (e2 (op (op x0 x0) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) x0) = x1)
  have e8 : ∀ (x0 : M), (i1 (op (op x0 x0) x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op (op x0 x0) x0)) = x0)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e14 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e12 x0)) : (i1 (d1 x0)) = (i1 (op (op x0 x0) x0))).trans ((e8 x0) : (i1 (op (op x0 x0) x0)) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (d1 x0) (op (op x1 x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (op x1 x2) x1)) x0)) (e13 x0).symm) : (op (op (d1 x0) (op (op x1 x2) x1)) x0) = (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) x0)).trans ((e6 x0 x1 x2) : (op (op (op (op x0 x0) x0) (op (op x1 x2) x1)) x0) = x1))
  have e25 : ∀ (x0 x2 x3 : M), (op (d1 x0) (op (op (op x3 x0) x2) (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (d1 x0) (op (op h x2) h)), (e24 x0 h x2)⟩) (op (d1 x0) (op (op (op x3 x0) x2) (op x3 x0))) x3 (e24 x0 (op x3 x0) x2)
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x1) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (d1 x1) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e26 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x1) (op (op x0 x0) x0)) x1)).trans ((e24 x1 x0 x0) : (op (op (d1 x1) (op (op x0 x0) x0)) x1) = x0))
  have e29 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e26 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1)))).trans ((e25 x1 (op x0 x1) x0) : (op (d1 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) = x0))
  have e30 : ∀ (x0 x1 x2 : M), (op (d1 x0) (op (op (op x1 x0) x2) (op x1 x0))) = x1 := fun x0 x1 x2 => ((e25 x0 x2 x1) : (op (d1 x0) (op (op (op x1 x0) x2) (op x1 x0))) = x1)
  obtain ⟨d3, e32⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e33 : ∀ (x0 : M), (d1 x0) = (d3 x0) := fun x0 => (((e13 x0).symm : (d1 x0) = (op (op x0 x0) x0)).trans ((e32 x0).symm : (op (op x0 x0) x0) = (d3 x0)))
  have e34 : ∀ (x0 x1 : M), (op (op (d1 x0) (d3 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d1 x0) h) x0)) (e32 x1)) : (op (op (d1 x0) (d3 x1)) x0) = (op (op (d1 x0) (op (op x1 x1) x1)) x0)).trans ((e24 x0 x1 x1) : (op (op (d1 x0) (op (op x1 x1) x1)) x0) = x1))
  have e51 : ∀ (x0 x1 : M), (op (op (d3 x0) (d3 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (d3 x1)) x0)) (e33 x0).symm) : (op (op (d3 x0) (d3 x1)) x0) = (op (op (d1 x0) (d3 x1)) x0)).trans ((e34 x0 x1) : (op (op (d1 x0) (d3 x1)) x0) = x1))
  have e54 : ∀ (x0 x2 : M), (d3 (op (op (d3 x0) x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op (d3 x0) h) x0)) (fun (h : M) => ⟨(d3 h), (e51 x0 h)⟩) (d3 (op (op (d3 x0) x2) x0)) x2 (e51 x0 (op (op (d3 x0) x2) x0))
  have e55 : ∀ (x0 x1 : M), (d3 (op (op (d3 x0) x1) x0)) = x1 := fun x0 x1 => ((e54 x0 x1) : (d3 (op (op (d3 x0) x1) x0)) = x1)
  have e57 : ∀ (x0 x1 : M), (op (d3 x0) (d3 x1)) = (d2 x1 x0) := fun x0 x1 => (((e29 (op (d3 x0) (d3 x1)) x0).symm : (op (d3 x0) (d3 x1)) = (d2 (op (op (d3 x0) (d3 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e51 x0 x1)) : (d2 (op (op (d3 x0) (d3 x1)) x0) x0) = (d2 x1 x0)))
  have e58 : ∀ (x0 : M), (i1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e33 x0).symm) : (i1 (d3 x0)) = (i1 (d1 x0))).trans ((e14 x0) : (i1 (d1 x0)) = x0))
  have e59 : ∀ (x1 : M), (d3 (i1 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(d3 h), (e58 h)⟩) (d3 (i1 x1)) x1 (e58 (i1 x1))
  have e60 : ∀ (x0 : M), (d3 (i1 x0)) = x0 := fun x0 => ((e59 x0) : (d3 (i1 x0)) = x0)
  have e63 : ∀ (x0 x1 : M), (op (op x0 (d3 x1)) (i1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (d3 x1)) (i1 x0))) (e60 x0).symm) : (op (op x0 (d3 x1)) (i1 x0)) = (op (op (d3 (i1 x0)) (d3 x1)) (i1 x0))).trans ((e51 (i1 x0) x1) : (op (op (d3 (i1 x0)) (d3 x1)) (i1 x0)) = x1))
  have e74 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) (i1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op (op h x1) (i1 x0)))) (e60 x0).symm) : (d3 (op (op x0 x1) (i1 x0))) = (d3 (op (op (d3 (i1 x0)) x1) (i1 x0)))).trans ((e55 (i1 x0) x1) : (d3 (op (op (d3 (i1 x0)) x1) (i1 x0))) = x1))
  have e85 : ∀ (x0 x1 : M), (op (d3 x0) x1) = (d2 (i1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0) h)) (e60 x1).symm) : (op (d3 x0) x1) = (op (d3 x0) (d3 (i1 x1)))).trans ((e57 x0 (i1 x1)) : (op (d3 x0) (d3 (i1 x1))) = (d2 (i1 x1) x0)))
  have e92 : ∀ (x0 x1 : M), (op x0 (i1 (d2 x0 (d3 x1)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i1 (d2 x0 (d3 x1))))) (e28 x0 (d3 x1)).symm) : (op x0 (i1 (d2 x0 (d3 x1)))) = (op (op (d2 x0 (d3 x1)) (d3 x1)) (i1 (d2 x0 (d3 x1))))).trans ((e63 (d2 x0 (d3 x1)) x1) : (op (op (d2 x0 (d3 x1)) (d3 x1)) (i1 (d2 x0 (d3 x1)))) = x1))
  have e106 : ∀ (x0 x1 : M), (d3 (op x0 (i1 (d2 x0 x1)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h (i1 (d2 x0 x1))))) (e28 x0 x1).symm) : (d3 (op x0 (i1 (d2 x0 x1)))) = (d3 (op (op (d2 x0 x1) x1) (i1 (d2 x0 x1))))).trans ((e74 (d2 x0 x1) x1) : (d3 (op (op (d2 x0 x1) x1) (i1 (d2 x0 x1)))) = x1))
  obtain ⟨d4, e145⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (i1 (d2 x0 x0))) := ⟨fun x0 => (op x0 (i1 (d2 x0 x0))), fun x0 => rfl⟩
  have e147 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e145 x0)) : (d3 (d4 x0)) = (d3 (op x0 (i1 (d2 x0 x0))))).trans ((e106 x0 x0) : (d3 (op x0 (i1 (d2 x0 x0)))) = x0))
  have e158 : ∀ (x0 : M), (i1 x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e147 x0).symm) : (i1 x0) = (i1 (d3 (d4 x0)))).trans ((e58 (d4 x0)) : (i1 (d3 (d4 x0))) = (d4 x0)))
  have e170 : ∀ (x0 x1 : M), (op x0 (d4 (d2 x0 (d3 x1)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e158 (d2 x0 (d3 x1))).symm) : (op x0 (d4 (d2 x0 (d3 x1)))) = (op x0 (i1 (d2 x0 (d3 x1))))).trans ((e92 x0 x1) : (op x0 (i1 (d2 x0 (d3 x1)))) = x1))
  have e179 : ∀ (x0 x1 : M), (op x0 (d4 (d2 x0 x1))) = (d4 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d4 (d2 x0 h)))) (e147 x1).symm) : (op x0 (d4 (d2 x0 x1))) = (op x0 (d4 (d2 x0 (d3 (d4 x1)))))).trans ((e170 x0 (d4 x1)) : (op x0 (d4 (d2 x0 (d3 (d4 x1))))) = (d4 x1)))
  have e213 : ∀ (x0 x1 x2 : M), (d2 (d4 (op (op (op x0 x1) x2) (op x0 x1))) x1) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d2 h x1)) (e158 (op (op (op x0 x1) x2) (op x0 x1))).symm) : (d2 (d4 (op (op (op x0 x1) x2) (op x0 x1))) x1) = (d2 (i1 (op (op (op x0 x1) x2) (op x0 x1))) x1)).trans ((e85 x1 (op (op (op x0 x1) x2) (op x0 x1))).symm : (d2 (i1 (op (op (op x0 x1) x2) (op x0 x1))) x1) = (op (d3 x1) (op (op (op x0 x1) x2) (op x0 x1))))).trans ((congrArg (fun (h : M) => (op h (op (op (op x0 x1) x2) (op x0 x1)))) (e33 x1).symm) : (op (d3 x1) (op (op (op x0 x1) x2) (op x0 x1))) = (op (d1 x1) (op (op (op x0 x1) x2) (op x0 x1))))).trans ((e30 x1 x0 x2) : (op (d1 x1) (op (op (op x0 x1) x2) (op x0 x1))) = x0))
  have e214 : ∀ (x1 x2 x3 : M), (d4 (op (op (op (d2 x3 x1) x1) x2) (op (d2 x3 x1) x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d4 (op (op (op h x1) x2) (op h x1))), (e213 h x1 x2)⟩) (d4 (op (op (op (d2 x3 x1) x1) x2) (op (d2 x3 x1) x1))) x3 (e213 (d2 x3 x1) x1 x2)
  obtain ⟨d5, e215⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d4 (op (op (op x0 x1) x0) (op x0 x1))) := ⟨fun x0 x1 => (d4 (op (op (op x0 x1) x0) (op x0 x1))), fun x0 x1 => rfl⟩
  have e217 : ∀ (x0 x1 : M), (d2 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e215 x0 x1)) : (d2 (d5 x0 x1) x1) = (d2 (d4 (op (op (op x0 x1) x0) (op x0 x1))) x1)).trans ((e213 x0 x1 x0) : (d2 (d4 (op (op (op x0 x1) x0) (op x0 x1))) x1) = x0))
  have e218 : ∀ (x0 x1 : M), (d5 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e215 (d2 x0 x1) x1) : (d5 (d2 x0 x1) x1) = (d4 (op (op (op (d2 x0 x1) x1) (d2 x0 x1)) (op (d2 x0 x1) x1)))).trans ((e214 x1 (d2 x0 x1) x0) : (d4 (op (op (op (d2 x0 x1) x1) (d2 x0 x1)) (op (d2 x0 x1) x1))) = x0))
  have e219 : ∀ (x0 x1 : M), (d4 (op (op x0 x1) x0)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 (op (op x0 x1) h))) (e28 x0 x0).symm) : (d4 (op (op x0 x1) x0)) = (d4 (op (op x0 x1) (op (d2 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (d4 (op (op h x1) (op (d2 x0 x0) x0)))) (e28 x0 x0).symm) : (d4 (op (op x0 x1) (op (d2 x0 x0) x0))) = (d4 (op (op (op (d2 x0 x0) x0) x1) (op (d2 x0 x0) x0))))).trans ((e214 x0 x1 x0) : (d4 (op (op (op (d2 x0 x0) x0) x1) (op (d2 x0 x0) x0))) = x0))
  have e244 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e217 x0 x1).symm) : (op x0 x1) = (op (d2 (d5 x0 x1) x1) x1)).trans ((e28 (d5 x0 x1) x1) : (op (d2 (d5 x0 x1) x1) x1) = (d5 x0 x1)))
  obtain ⟨d7, e272⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e274 : ∀ (x0 : M), (d4 (d7 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e272 x0)) : (d4 (d7 x0)) = (d4 (op (op x0 x0) x0))).trans ((e219 x0 x0) : (d4 (op (op x0 x0) x0)) = x0))
  have e287 : ∀ (x0 x1 : M), (d4 (op (d4 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (op h x1))) (e179 x1 x0).symm) : (d4 (op (d4 x0) x1)) = (d4 (op (op x1 (d4 (d2 x1 x0))) x1))).trans ((e219 x1 (d4 (d2 x1 x0))) : (d4 (op (op x1 (d4 (d2 x1 x0))) x1)) = x1))
  have e324 : ∀ (x0 x1 : M), (d4 (d5 (d4 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h)) (e244 (d4 x0) x1).symm) : (d4 (d5 (d4 x0) x1)) = (d4 (op (d4 x0) x1))).trans ((e287 x0 x1) : (d4 (op (d4 x0) x1)) = x1))
  have e331 : ∀ (x0 x1 : M), (d4 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (d5 h x1))) (e274 x0).symm) : (d4 (d5 x0 x1)) = (d4 (d5 (d4 (d7 x0)) x1))).trans ((e324 (d7 x0) x1) : (d4 (d5 (d4 (d7 x0)) x1)) = x1))
  have e341 : ∀ (x0 x1 : M), (d4 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h)) (e218 x0 x1).symm) : (d4 x0) = (d4 (d5 (d2 x0 x1) x1))).trans ((e331 (d2 x0 x1) x1) : (d4 (d5 (d2 x0 x1) x1)) = x1))
  intro ua ub
  exact (e341 ua ua).symm.trans (e341 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

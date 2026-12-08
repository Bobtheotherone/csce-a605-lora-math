import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x2))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x2))) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 (op x3 x1))) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 (op x3 x1))) x0) = x2)
    have s2_4 : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) := (hyp : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op (op c910 c911) c910) c900) (op c910 (op c900 c911))) c910)).trans ((congrArg (fun (h : M) => (op (op h (op c910 (op c900 c911))) c910)) s2_4) : (op (op (op (op (op c910 c911) c910) c900) (op c910 (op c900 c911))) c910) = (op (op (op (op (op c910 c911) c910) c901) (op c910 (op c900 c911))) c910))).trans ((s2_3 c910 c911 c901 c900) : (op (op (op (op (op c910 c911) c910) c901) (op c910 (op c900 c911))) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x2) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x2) x1) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 (op x3 x1))) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 (op x3 x1))) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) h), (e6 x0 x1 h)⟩) (op (op (op x0 x1) x0) (i1 x3 x0 x1)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x2) x1) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0))
  have e13 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e10 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 x2) x1) (i1 x0 x1 x2))).trans ((e9 x1 x2 x0) : (op (op (op x1 x2) x1) (i1 x0 x1 x2)) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0 x1) x2) = (d1 x2 (op x0 x1) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e11 x0 x1 (op x0 x1)).symm) : (op (d1 (op x0 x1) x0 x1) x2) = (op (op (op (op x0 x1) x0) (op x0 x1)) x2)).trans ((e11 (op x0 x1) x0 x2) : (op (op (op (op x0 x1) x0) (op x0 x1)) x2) = (d1 x2 (op x0 x1) x0)))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 (op x3 x2))) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 (op x3 x2))) x1)) (e11 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 (op x3 x2))) x1) = (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x2))) x1)).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x2))) x1) = x0))
  have e23 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 x1) x1 x2) (op x1 (op x3 x2))) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 (op x3 x2))), (e22 h x1 x2 x3)⟩) (op (d1 (op x4 x1) x1 x2) (op x1 (op x3 x2))) x4 (e22 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e24⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) (op x1 (op x0 x0))) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op x1 (op x0 x0))), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e24 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) (op x1 (op x0 x0))) x1)).trans ((e22 x0 x1 x0 x0) : (op (op (d1 x0 x1 x0) (op x1 (op x0 x0))) x1) = x0))
  have e27 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e24 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) (op x1 (op (op x0 x1) (op x0 x1))))).trans ((e23 x1 (op x0 x1) (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) (op x1 (op (op x0 x1) (op x0 x1)))) = x0))
  have e28 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 x1) x1 x2) (op x1 (op x3 x2))) = x0 := fun x0 x1 x2 x3 => ((e23 x1 x2 x3 x0) : (op (d1 (op x0 x1) x1 x2) (op x1 (op x3 x2))) = x0)
  have e29 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 (op x3 x2))) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 (op x3 x2))) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e22 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 (op x3 x2))) x1) x1 x2) x4 (e22 (op (op x4 (op x1 (op x3 x2))) x1) x1 x2 x3)
  have e30 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 (op x2 x3))) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e29 x1 x3 x2 x0) : (d1 (op (op x0 (op x1 (op x2 x3))) x1) x1 x3) = x0)
  have e40 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (d1 x0 x1 x2) (op x1 h)) x1)) (e22 x3 x2 x0 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = (op (op (d1 x0 x1 x2) (op x1 (op (op (d1 x3 x2 x0) (op x2 (op x0 x0))) x2))) x1)).trans ((e22 x0 x1 x2 (op (d1 x3 x2 x0) (op x2 (op x0 x0)))) : (op (op (d1 x0 x1 x2) (op x1 (op (op (d1 x3 x2 x0) (op x2 (op x0 x0))) x2))) x1) = x0))
  have e46 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d2 (d1 x2 x0 x1) x2) := fun x0 x1 x2 => (((e27 (op (op x0 x1) x0) x2).symm : (op (op x0 x1) x0) = (d2 (op (op (op x0 x1) x0) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e11 x0 x1 x2)) : (d2 (op (op (op x0 x1) x0) x2) x2) = (d2 (d1 x2 x0 x1) x2)))
  have e66 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x0)) (op x0 x0) x0) = x0 := fun x0 x1 => (((e17 x0 x0 (op x0 (op x1 x0))).symm : (d1 (op x0 (op x1 x0)) (op x0 x0) x0) = (op (d1 (op x0 x0) x0 x0) (op x0 (op x1 x0)))).trans ((e28 x0 x0 x0 x1) : (op (d1 (op x0 x0) x0 x0) (op x0 (op x1 x0))) = x0))
  have e117 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e40 x0 x1 x3 (op x0 x2)).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) (op x1 (op x0 x2))) x1) x1 x2)).trans ((e30 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (d1 x0 x1 x3) (op x1 (op x0 x2))) x1) x1 x2) = (d1 x0 x1 x3)))
  have e121 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e117 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e12 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e122 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e117 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e13 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e159 : ∀ (x0 x1 : M), (d1 (op x0 x1) (op x0 x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) (op x0 x0) x0)) (e26 x1 x0).symm) : (d1 (op x0 x1) (op x0 x0) x0) = (d1 (op x0 (op (d2 x1 x0) x0)) (op x0 x0) x0)).trans ((e66 x0 (d2 x1 x0)) : (d1 (op x0 (op (d2 x1 x0) x0)) (op x0 x0) x0) = x0))
  have e162 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (op x1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x0 x0) (op x1 x0)))) (e66 x0 x0).symm) : (op x0 (op (op x0 x0) (op x1 x0))) = (op (d1 (op x0 (op x0 x0)) (op x0 x0) x0) (op (op x0 x0) (op x1 x0)))).trans ((e28 x0 (op x0 x0) x0 x1) : (op (d1 (op x0 (op x0 x0)) (op x0 x0) x0) (op (op x0 x0) (op x1 x0))) = x0))
  have e176 : ∀ (x0 x1 x2 : M), (op x0 x1) = (i1 x0 (op x0 x0) x2) := fun x0 x1 x2 => (((e121 (op x0 x1) (op x0 x0) x0 x2).symm : (op x0 x1) = (i1 (d1 (op x0 x1) (op x0 x0) x0) (op x0 x0) x2)).trans ((congrArg (fun (h : M) => (i1 h (op x0 x0) x2)) (e159 x0 x1)) : (i1 (d1 (op x0 x1) (op x0 x0) x0) (op x0 x0) x2) = (i1 x0 (op x0 x0) x2)))
  have e193 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 (op x0 x0) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e176 x0 x2 x1).symm) : (d2 (i1 x0 (op x0 x0) x1) x2) = (d2 (op x0 x2) x2)).trans ((e27 x0 x2) : (d2 (op x0 x2) x2) = x0))
  have e205 : ∀ (x1 x2 x3 : M), (i1 (d2 x3 x2) (op (d2 x3 x2) (d2 x3 x2)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(i1 h (op h h) x1), (e193 h x1 x2)⟩) (i1 (d2 x3 x2) (op (d2 x3 x2) (d2 x3 x2)) x1) x3 (e193 (d2 x3 x2) x1 x2)
  obtain ⟨d3, e206⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i1 x0 (op x0 x0) x0) := ⟨fun x0 => (i1 x0 (op x0 x0) x0), fun x0 => rfl⟩
  have e207 : ∀ (x0 : M), (i1 x0 (op x0 x0) x0) = (d3 x0) := fun x0 => ((e206 x0).symm : (i1 x0 (op x0 x0) x0) = (d3 x0))
  have e208 : ∀ (x0 x1 : M), (d2 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e206 x0)) : (d2 (d3 x0) x1) = (d2 (i1 x0 (op x0 x0) x0) x1)).trans ((e193 x0 x0 x1) : (d2 (i1 x0 (op x0 x0) x0) x1) = x0))
  have e209 : ∀ (x0 x1 : M), (d3 (d2 x0 x1)) = x0 := fun x0 x1 => (((e206 (d2 x0 x1)) : (d3 (d2 x0 x1)) = (i1 (d2 x0 x1) (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1))).trans ((e205 (d2 x0 x1) x1 x0) : (i1 (d2 x0 x1) (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) = x0))
  have e215 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e208 x0 x1).symm) : (op x0 x1) = (op (d2 (d3 x0) x1) x1)).trans ((e26 (d3 x0) x1) : (op (d2 (d3 x0) x1) x1) = (d3 x0)))
  have e217 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d3 (op (op x1 x2) x1)) := fun x0 x1 x2 => (((e209 (d1 x0 x1 x2) x0).symm : (d1 x0 x1 x2) = (d3 (d2 (d1 x0 x1 x2) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e46 x1 x2 x0).symm) : (d3 (d2 (d1 x0 x1 x2) x0)) = (d3 (op (op x1 x2) x1))))
  have e223 : ∀ (x0 : M), (i1 x0 (d3 x0) x0) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 x0 h x0)) (e215 x0 x0).symm) : (i1 x0 (d3 x0) x0) = (i1 x0 (op x0 x0) x0)).trans ((e207 x0) : (i1 x0 (op x0 x0) x0) = (d3 x0)))
  have e224 : ∀ (x0 x1 : M), (d1 (d3 x0) (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 x0) x1)) (e223 x0).symm) : (d1 (d3 x0) (d3 x0) x1) = (d1 (i1 x0 (d3 x0) x0) (d3 x0) x1)).trans ((e122 x0 (d3 x0) x0 x1) : (d1 (i1 x0 (d3 x0) x0) (d3 x0) x1) = x0))
  have e227 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d1 x0 x0 x2) := fun x0 x1 x2 => ((((e224 (d2 x0 x1) x2).symm : (d2 x0 x1) = (d1 (d3 (d2 x0 x1)) (d3 (d2 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d1 h (d3 (d2 x0 x1)) x2)) (e209 x0 x1)) : (d1 (d3 (d2 x0 x1)) (d3 (d2 x0 x1)) x2) = (d1 x0 (d3 (d2 x0 x1)) x2))).trans ((congrArg (fun (h : M) => (d1 x0 h x2)) (e209 x0 x1)) : (d1 x0 (d3 (d2 x0 x1)) x2) = (d1 x0 x0 x2)))
  have e229 : ∀ (x0 x1 : M), (d3 (d1 x0 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h)) (e227 x0 x0 x1).symm) : (d3 (d1 x0 x0 x1)) = (d3 (d2 x0 x0))).trans ((e209 x0 x0) : (d3 (d2 x0 x0)) = x0))
  have e232 : ∀ (x0 : M), (d3 x0) = x0 := fun x0 => ((((((e215 x0 (d3 (d3 x0))).symm : (d3 x0) = (op x0 (d3 (d3 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e215 (d3 x0) (d3 x0)).symm) : (op x0 (d3 (d3 x0))) = (op x0 (op (d3 x0) (d3 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (d3 x0) h))) (e215 x0 x0).symm) : (op x0 (op (d3 x0) (d3 x0))) = (op x0 (op (d3 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (e215 x0 x0).symm) : (op x0 (op (d3 x0) (op x0 x0))) = (op x0 (op (op x0 x0) (op x0 x0))))).trans ((e162 x0 x0) : (op x0 (op (op x0 x0) (op x0 x0))) = x0))
  have e234 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = x0 := fun x0 x1 => (((e232 (d1 x0 x0 x1)).symm : (d1 x0 x0 x1) = (d3 (d1 x0 x0 x1))).trans ((e229 x0 x1) : (d3 (d1 x0 x0 x1)) = x0))
  have e235 : ∀ (x0 x1 : M), (i1 x0 x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0 x1)) (e234 x0 x0).symm) : (i1 x0 x0 x1) = (i1 (d1 x0 x0 x0) x0 x1)).trans ((e121 x0 x0 x0 x1) : (i1 (d1 x0 x0 x0) x0 x1) = x0))
  have e236 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = x1 := fun x0 x1 x2 => (((((((e217 x0 x1 x2) : (d1 x0 x1 x2) = (d3 (op (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d3 (op h x1))) (e215 x1 x2)) : (d3 (op (op x1 x2) x1)) = (d3 (op (d3 x1) x1)))).trans ((congrArg (fun (h : M) => (d3 (op h x1))) (e232 x1)) : (d3 (op (d3 x1) x1)) = (d3 (op x1 x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e215 x1 x1)) : (d3 (op x1 x1)) = (d3 (d3 x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e232 x1)) : (d3 (d3 x1)) = (d3 x1))).trans ((e232 x1) : (d3 x1) = x1))
  have e237 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e235 x0 x0).symm : x0 = (i1 x0 x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e236 x1 x0 x0).symm) : (i1 x0 x0 x0) = (i1 (d1 x1 x0 x0) x0 x0))).trans ((e121 x1 x0 x0 x0) : (i1 (d1 x1 x0 x0) x0 x0) = x1))
  intro ua ub
  exact (e237 ua ua).symm.trans (e237 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x2))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

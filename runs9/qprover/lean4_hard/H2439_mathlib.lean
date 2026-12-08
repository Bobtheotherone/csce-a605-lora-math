import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c900) (op c900 c911)) (op c900 c900)) = (op (op (op c910 c901) (op c901 c911)) (op c901 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) x0) x0) = x1)
    have s2_4 : (op (op (op c910 c900) (op c900 c911)) (op c900 c900)) = (op (op (op c910 c901) (op c901 c911)) (op c901 c901)) := (hyp : (op (op (op c910 c900) (op c900 c911)) (op c900 c900)) = (op (op (op c910 c901) (op c901 c911)) (op c901 c901)))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op (op (op c910 c900) (op c900 c911)) (op c900 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op (op c910 c900) (op c900 c911)) (op c900 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op c901 c911)) (op c901 c901)) c910) c910))).trans ((s2_3 c910 c901 c911) : (op (op (op (op (op c910 c901) (op c901 c911)) (op c901 c901)) c910) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (i1 x3 x1 x2)) (op (i1 x3 x1 x2) x2)) (op (i1 x3 x1 x2) (i1 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x0) (op x0 x2)) (op x0 x0))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x0) (op x0 x2)) (op x0 x0))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x0) (op x0 x2)) (op x0 x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) x0) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) x0 x2) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op x0 (i1 x3 x0 x2)) (op (i1 x3 x0 x2) x2)) (op (i1 x3 x0 x2) (i1 x3 x0 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op (op x0 h) (op h x2)) (op h h)), (e6 x0 h x2)⟩) (op (op (op x0 (i1 x3 x0 x2)) (op (i1 x3 x0 x2) x2)) (op (i1 x3 x0 x2) (i1 x3 x0 x2))) x3 (e6 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x0) (op x0 x2)) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 (i1 x0 x1 x2)) (op (i1 x0 x1 x2) x2)) (op (i1 x0 x1 x2) (i1 x0 x1 x2)))).trans ((e7 x1 x2 x0) : (op (op (op x1 (i1 x0 x1 x2)) (op (i1 x0 x1 x2) x2)) (op (i1 x0 x1 x2) (i1 x0 x1 x2))) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x0 x2).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1) x1)).trans ((e4 x1 x0 x2) : (op (op (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1) x1) = x0))
  have e16 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e15 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e15 (op x3 x1) x1 x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 x0 x1) := fun x0 x1 => ((e17 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d2 x0 x1))
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e15 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e16 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e21 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e16 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e22 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e15 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e15 (op (op x3 x1) x1) x1 x2)
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e22 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e24 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e15 (i1 x0 x1 x2) x1 x2).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e11 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e32 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e20 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e15 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) x1) x1) = (d2 x0 x1)))
  have e35 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e20 (d1 x0 x1 x0) x1).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e18 x0 x1)) : (d2 (op (d1 x0 x1 x0) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e41 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e20 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d2 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e21 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d2 x0 x1)))
  have e44 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1 x0) (op x0 x0) x2) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x0) x2)) (e9 x1 x0 x0).symm) : (d1 (d1 x0 x1 x0) (op x0 x0) x2) = (d1 (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) (op x0 x0) x2)).trans ((e23 (op x1 x0) (op x0 x0) x2) : (d1 (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) (op x0 x0) x2) = (op x1 x0)))
  have e46 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e15 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e23 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e49 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e46 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e57 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (op x1 x1) x2) = (d1 x1 x0 x1) := fun x0 x1 x2 => (((e24 (op x0 x1) (op x1 x1) x2) : (i1 (op x0 x1) (op x1 x1) x2) = (op (op (op x0 x1) (op x1 x1)) (op x1 x1))).trans ((e9 x0 x1 x1) : (op (op (op x0 x1) (op x1 x1)) (op x1 x1)) = (d1 x1 x0 x1)))
  have e73 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 x0 x1 x2) (op x0 x0) x3) = (op x1 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h (op x0 x0) x3)) (e46 x0 x1 x0 x2).symm) : (d1 (d1 x0 x1 x2) (op x0 x0) x3) = (d1 (d1 x0 x1 x0) (op x0 x0) x3)).trans ((e44 x0 x1 x3) : (d1 (d1 x0 x1 x0) (op x0 x0) x3) = (op x1 x0)))
  have e81 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x0) x0) = (i1 x1 (op x0 x0) x2) := fun x0 x1 x2 => (((e57 (d2 x1 x0) x0 x2).symm : (d1 x0 (d2 x1 x0) x0) = (i1 (op (d2 x1 x0) x0) (op x0 x0) x2)).trans ((congrArg (fun (h : M) => (i1 h (op x0 x0) x2)) (e19 x1 x0)) : (i1 (op (d2 x1 x0) x0) (op x0 x0) x2) = (i1 x1 (op x0 x0) x2)))
  have e117 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (d1 x1 (op x0 x0) x2) x0) x0) = x1 := fun x0 x1 x2 => (((e81 x0 (d1 x1 (op x0 x0) x2) x0) : (d1 x0 (d2 (d1 x1 (op x0 x0) x2) x0) x0) = (i1 (d1 x1 (op x0 x0) x2) (op x0 x0) x0)).trans ((e49 x1 (op x0 x0) x2 x0) : (i1 (d1 x1 (op x0 x0) x2) (op x0 x0) x0) = x1))
  have e167 : ∀ (x0 x2 x3 : M), (d2 (d1 (d1 x0 x3 x0) (op x0 x0) x2) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 x0 h x0)) (fun (h : M) => ⟨(d2 (d1 h (op x0 x0) x2) x0), (e117 x0 h x2)⟩) (d2 (d1 (d1 x0 x3 x0) (op x0 x0) x2) x0) x3 (e117 x0 (d1 x0 x3 x0) x2)
  obtain ⟨d3, e168⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d1 x0 (op x1 x1) x0) x1) := ⟨fun x0 x1 => (d2 (d1 x0 (op x1 x1) x0) x1), fun x0 x1 => rfl⟩
  have e170 : ∀ (x0 x1 : M), (d1 x0 (d3 x1 x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h x0)) (e168 x1 x0)) : (d1 x0 (d3 x1 x0) x0) = (d1 x0 (d2 (d1 x1 (op x0 x0) x1) x0) x0)).trans ((e117 x0 x1 x1) : (d1 x0 (d2 (d1 x1 (op x0 x0) x1) x0) x0) = x1))
  have e171 : ∀ (x0 x1 : M), (d3 (d1 x0 x1 x0) x0) = x1 := fun x0 x1 => (((e168 (d1 x0 x1 x0) x0) : (d3 (d1 x0 x1 x0) x0) = (d2 (d1 (d1 x0 x1 x0) (op x0 x0) (d1 x0 x1 x0)) x0)).trans ((e167 x0 (d1 x0 x1 x0) x1) : (d2 (d1 (d1 x0 x1 x0) (op x0 x0) (d1 x0 x1 x0)) x0) = x1))
  obtain ⟨d4, e173⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (op x1 x1) x0) := ⟨fun x0 x1 => (d1 x0 (op x1 x1) x0), fun x0 x1 => rfl⟩
  have e174 : ∀ (x0 x1 : M), (d1 x0 (op x1 x1) x0) = (d4 x0 x1) := fun x0 x1 => ((e173 x0 x1).symm : (d1 x0 (op x1 x1) x0) = (d4 x0 x1))
  have e175 : ∀ (x0 x1 : M), (d1 x0 (d2 (d4 x1 x0) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 (d2 h x0) x0)) (e173 x1 x0)) : (d1 x0 (d2 (d4 x1 x0) x0) x0) = (d1 x0 (d2 (d1 x1 (op x0 x0) x1) x0) x0)).trans ((e117 x0 x1 x1) : (d1 x0 (d2 (d1 x1 (op x0 x0) x1) x0) x0) = x1))
  have e186 : ∀ (x0 x1 x2 : M), (d1 x0 (d3 x1 x0) x2) = x1 := fun x0 x1 x2 => (((e46 x0 (d3 x1 x0) x0 x2).symm : (d1 x0 (d3 x1 x0) x2) = (d1 x0 (d3 x1 x0) x0)).trans ((e170 x0 x1) : (d1 x0 (d3 x1 x0) x0) = x1))
  have e188 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = (d2 x1 (d3 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e170 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d1 x1 (d3 x0 x1) x1) (d3 x0 x1))).trans ((e32 x1 (d3 x0 x1) x1) : (op (d1 x1 (d3 x0 x1) x1) (d3 x0 x1)) = (d2 x1 (d3 x0 x1))))
  have e195 : ∀ (x0 x1 : M), (d3 (d2 (d2 x0 x1) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0)) (e35 x0 x1).symm) : (d3 (d2 (d2 x0 x1) x1) x0) = (d3 (d1 x0 x1 x0) x0)).trans ((e171 x0 x1) : (d3 (d1 x0 x1 x0) x0) = x1))
  have e210 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x1) x2) = (d4 x0 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 h (op x1 x1) x2)) (e175 x1 x0).symm) : (d1 x0 (op x1 x1) x2) = (d1 (d1 x1 (d2 (d4 x0 x1) x1) x1) (op x1 x1) x2)).trans ((e73 x1 (d2 (d4 x0 x1) x1) x1 x2) : (d1 (d1 x1 (d2 (d4 x0 x1) x1) x1) (op x1 x1) x2) = (op (d2 (d4 x0 x1) x1) x1))).trans ((e19 (d4 x0 x1) x1) : (op (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e213 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((e171 x1 (d2 (d4 x0 x1) x1)).symm : (d2 (d4 x0 x1) x1) = (d3 (d1 x1 (d2 (d4 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e175 x1 x0)) : (d3 (d1 x1 (d2 (d4 x0 x1) x1) x1) x1) = (d3 x0 x1)))
  have e231 : ∀ (x0 x1 : M), (d4 (op x0 (op x1 x1)) x1) = (d2 x0 (op x1 x1)) := fun x0 x1 => (((e174 (op x0 (op x1 x1)) x1).symm : (d4 (op x0 (op x1 x1)) x1) = (d1 (op x0 (op x1 x1)) (op x1 x1) (op x0 (op x1 x1)))).trans ((e41 x0 (op x1 x1) (op x0 (op x1 x1))) : (d1 (op x0 (op x1 x1)) (op x1 x1) (op x0 (op x1 x1))) = (d2 x0 (op x1 x1))))
  have e239 : ∀ (x0 x1 : M), (op x0 x0) = (d3 (d4 x1 x0) x1) := fun x0 x1 => (((e171 x1 (op x0 x0)).symm : (op x0 x0) = (d3 (d1 x1 (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e174 x1 x0)) : (d3 (d1 x1 (op x0 x0) x1) x1) = (d3 (d4 x1 x0) x1)))
  have e287 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e213 x0 x1).symm) : (op (d3 x0 x1) x1) = (op (d2 (d4 x0 x1) x1) x1)).trans ((e19 (d4 x0 x1) x1) : (op (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e314 : ∀ (x0 x1 x2 : M), (op (op (d4 x0 x1) (op x1 x2)) (op x1 x1)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op h (op x1 x2)) (op x1 x1))) (e287 x0 x1).symm) : (op (op (d4 x0 x1) (op x1 x2)) (op x1 x1)) = (op (op (op (d3 x0 x1) x1) (op x1 x2)) (op x1 x1))).trans ((e9 (d3 x0 x1) x1 x2) : (op (op (op (d3 x0 x1) x1) (op x1 x2)) (op x1 x1)) = (d1 x1 (d3 x0 x1) x2))).trans ((e186 x1 x0 x2) : (d1 x1 (d3 x0 x1) x2) = x0))
  have e1012 : ∀ (x1 x2 x3 : M), (op (d4 (op x3 (op x1 x1)) x1) (op x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d4 h x1) (op x1 x2)), (e314 h x1 x2)⟩) (op (d4 (op x3 (op x1 x1)) x1) (op x1 x2)) x3 (e314 (op x3 (op x1 x1)) x1 x2)
  obtain ⟨d6, e1013⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (d4 x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (d4 x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e1015 : ∀ (x0 x1 : M), (op (d6 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e1013 x0 x1)) : (op (d6 x0 x1) (op x1 x1)) = (op (op (d4 x0 x1) (op x1 x0)) (op x1 x1))).trans ((e314 x0 x1 x0) : (op (op (d4 x0 x1) (op x1 x0)) (op x1 x1)) = x0))
  have e1017 : ∀ (x0 x1 x2 : M), (op (d2 x0 (op x1 x1)) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e231 x0 x1).symm) : (op (d2 x0 (op x1 x1)) (op x1 x2)) = (op (d4 (op x0 (op x1 x1)) x1) (op x1 x2))).trans ((e1012 x1 x2 x0) : (op (d4 (op x0 (op x1 x1)) x1) (op x1 x2)) = x0))
  have e1056 : ∀ (x0 x1 : M), (d2 x0 (op x1 x1)) = (d6 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e1015 x0 x1).symm) : (d2 x0 (op x1 x1)) = (d2 (op (d6 x0 x1) (op x1 x1)) (op x1 x1))).trans ((e20 (d6 x0 x1) (op x1 x1)) : (d2 (op (d6 x0 x1) (op x1 x1)) (op x1 x1)) = (d6 x0 x1)))
  have e1206 : ∀ (x0 x1 : M), (d6 (d6 x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (d6 h x1)) (e1056 x0 x1).symm) : (d6 (d6 x0 x1) x1) = (d6 (d2 x0 (op x1 x1)) x1)).trans ((e1056 (d2 x0 (op x1 x1)) x1).symm : (d6 (d2 x0 (op x1 x1)) x1) = (d2 (d2 x0 (op x1 x1)) (op x1 x1)))).trans ((e35 x0 (op x1 x1)).symm : (d2 (d2 x0 (op x1 x1)) (op x1 x1)) = (d1 x0 (op x1 x1) x0))).trans ((e210 x0 x1 x0) : (d1 x0 (op x1 x1) x0) = (d4 x0 x1)))
  have e1219 : ∀ (x0 x1 x2 : M), (op (d6 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e1056 x0 x1).symm) : (op (d6 x0 x1) (op x1 x2)) = (op (d2 x0 (op x1 x1)) (op x1 x2))).trans ((e1017 x0 x1 x2) : (op (d2 x0 (op x1 x1)) (op x1 x2)) = x0))
  have e1226 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x2)) = (d6 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x2))) (e1219 x0 x1 x2).symm) : (d2 x0 (op x1 x2)) = (d2 (op (d6 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e20 (d6 x0 x1) (op x1 x2)) : (d2 (op (d6 x0 x1) (op x1 x2)) (op x1 x2)) = (d6 x0 x1)))
  have e1313 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 (d4 x2 x0) x2) := fun x0 x1 x2 => (((((e195 x2 (op x0 x1)).symm : (op x0 x1) = (d3 (d2 (d2 x2 (op x0 x1)) (op x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e1226 (d2 x2 (op x0 x1)) x0 x1)) : (d3 (d2 (d2 x2 (op x0 x1)) (op x0 x1)) x2) = (d3 (d6 (d2 x2 (op x0 x1)) x0) x2))).trans ((congrArg (fun (h : M) => (d3 (d6 h x0) x2)) (e1226 x2 x0 x1)) : (d3 (d6 (d2 x2 (op x0 x1)) x0) x2) = (d3 (d6 (d6 x2 x0) x0) x2))).trans ((congrArg (fun (h : M) => (d3 h x2)) (e1206 x2 x0)) : (d3 (d6 (d6 x2 x0) x0) x2) = (d3 (d4 x2 x0) x2)))
  have e1422 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => (((e239 x0 x0) : (op x0 x0) = (d3 (d4 x0 x0) x0)).trans ((e1313 x0 x1 x0).symm : (d3 (d4 x0 x0) x0) = (op x0 x1)))
  have e1475 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1422 x0 x1)) : (d2 (op x0 x0) x1) = (d2 (op x0 x1) x1)).trans ((e20 x0 x1) : (d2 (op x0 x1) x1) = x0))
  have e1531 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((e1422 x0 (d3 x0 (op x1 x1))) : (op x0 x0) = (op x0 (d3 x0 (op x1 x1)))).trans ((e188 x0 (op x1 x1)) : (op x0 (d3 x0 (op x1 x1))) = (d2 (op x1 x1) (d3 x0 (op x1 x1))))).trans ((e1475 x1 (d3 x0 (op x1 x1))) : (d2 (op x1 x1) (d3 x0 (op x1 x1))) = x1))
  intro ua ub
  exact (e1531 ua ua).symm.trans (e1531 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x0 x2)) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x1 x2)) x0) (op x1 x3))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x1 x2)) x0) (op x1 x3)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op (op c910 c910) c910) (op c910 c911)) c900) = (op (op (op (op c910 c910) c910) (op c910 c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) x0) (op x0 x1)) x2) (op x0 x3)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x0) x0) (op x0 x1)) x2) (op x0 x3)) = x2)
    have s2_4 : (op (op (op (op c910 c910) c910) (op c910 c911)) c900) = (op (op (op (op c910 c910) c910) (op c910 c911)) c901) := (hyp : (op (op (op (op c910 c910) c910) (op c910 c911)) c900) = (op (op (op (op c910 c910) c910) (op c910 c911)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op (op c910 c910) c910) (op c910 c911)) c900) (op c910 c900))).trans ((congrArg (fun (h : M) => (op h (op c910 c900))) s2_4) : (op (op (op (op (op c910 c910) c910) (op c910 c911)) c900) (op c910 c900)) = (op (op (op (op (op c910 c910) c910) (op c910 c911)) c901) (op c910 c900)))).trans ((s2_3 c910 c911 c901 c900) : (op (op (op (op (op c910 c910) c910) (op c910 c911)) c901) (op c910 c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (op x1 x1) x1) (op x1 x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x1 x1) x1) (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x1 x1) x1) (op x1 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x1 x1) x1) (op x1 x2)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op (op x1 x1) x1) (op x1 x2)) x0) x1 x2) x0 (e2 x1 x2 (op (op (op (op x1 x1) x1) (op x1 x2)) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) x0) (op x0 x1)) x2) (op x0 x3)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x0) x0) (op x0 x1)) x2) (op x0 x3)) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x0 x0) x0) (op x0 x1)) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op (op x0 x0) x0) (op x0 x1)) x2) x0 x1) = x2)
  have e8 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x0) x0) (op x0 x1)) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op (op x0 x0) x0) (op x0 x1)) h), (e6 x0 x1 h)⟩) (op (op (op (op x0 x0) x0) (op x0 x1)) (i1 x3 x0 x1)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e9⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op (op x1 x1) x1) (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op (op (op x1 x1) x1) (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op x0 x1)) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e9 x2 x0 x1).symm : (op (op (op (op x0 x0) x0) (op x0 x1)) x2) = (d1 x2 x0 x1))
  have e11 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e9 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op (op x1 x1) x1) (op x1 x2)) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op (op (op x1 x1) x1) (op x1 x2)) x0) x1 x2) = x0))
  have e12 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e9 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op (op x1 x1) x1) (op x1 x2)) (i1 x0 x1 x2))).trans ((e8 x1 x2 x0) : (op (op (op (op x1 x1) x1) (op x1 x2)) (i1 x0 x1 x2)) = x0))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x3))) (e10 x1 x2 x0).symm) : (op (d1 x0 x1 x2) (op x1 x3)) = (op (op (op (op (op x1 x1) x1) (op x1 x2)) x0) (op x1 x3))).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 x1) x1) (op x1 x2)) x0) (op x1 x3)) = x0))
  have e16 : ∀ (x1 x2 x3 x4 : M), (d1 (op x4 (op x1 x3)) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x3))) (fun (h : M) => ⟨(d1 h x1 x2), (e15 h x1 x2 x3)⟩) (d1 (op x4 (op x1 x3)) x1 x2) x4 (e15 (op x4 (op x1 x3)) x1 x2 x3)
  have e17 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 x2)) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e16 x1 x3 x2 x0) : (d1 (op x0 (op x1 x2)) x1 x3) = x0)
  have e18 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((e15 (i1 x0 x1 x2) x1 x2 x3).symm : (i1 x0 x1 x2) = (op (d1 (i1 x0 x1 x2) x1 x2) (op x1 x3))).trans ((congrArg (fun (h : M) => (op h (op x1 x3))) (e12 x0 x1 x2)) : (op (d1 (i1 x0 x1 x2) x1 x2) (op x1 x3)) = (op x0 (op x1 x3))))
  have e21 : ∀ (x0 x1 x2 x3 x4 : M), (op (d1 x0 (d1 x1 x2 x3) x4) x1) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op (d1 x0 (d1 x1 x2 x3) x4) h)) (e15 x1 x2 x3 x0).symm) : (op (d1 x0 (d1 x1 x2 x3) x4) x1) = (op (d1 x0 (d1 x1 x2 x3) x4) (op (d1 x1 x2 x3) (op x2 x0)))).trans ((e15 x0 (d1 x1 x2 x3) x4 (op x2 x0)) : (op (d1 x0 (d1 x1 x2 x3) x4) (op (d1 x1 x2 x3) (op x2 x0))) = x0))
  have e25 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e15 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (d1 x0 x1 x3) (op x1 x0)) x1 x2)).trans ((e17 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (d1 x0 x1 x3) (op x1 x0)) x1 x2) = (d1 x0 x1 x3)))
  have e27 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e17 x0 x1 x3 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (op x0 (op x1 x3)) x1 x0) (op x1 x2))).trans ((e15 (op x0 (op x1 x3)) x1 x0 x2) : (op (d1 (op x0 (op x1 x3)) x1 x0) (op x1 x2)) = (op x0 (op x1 x3))))
  have e28 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e25 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e11 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e35 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op (i1 (op (op x1 x1) x1) x1 x3) x0) := fun x0 x1 x2 x3 => (((e10 x1 x2 x0).symm : (d1 x0 x1 x2) = (op (op (op (op x1 x1) x1) (op x1 x2)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e18 (op (op x1 x1) x1) x1 x3 x2).symm) : (op (op (op (op x1 x1) x1) (op x1 x2)) x0) = (op (i1 (op (op x1 x1) x1) x1 x3) x0)))
  have e41 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op x0 (i1 x1 x2 x3)) x1 x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 (op x0 h) x1 x4)) (e18 x1 x2 x3 x0)) : (d1 (op x0 (i1 x1 x2 x3)) x1 x4) = (d1 (op x0 (op x1 (op x2 x0))) x1 x4)).trans ((e17 x0 x1 (op x2 x0) x4) : (d1 (op x0 (op x1 (op x2 x0))) x1 x4) = x0))
  have e43 : ∀ (x1 x2 x3 x4 x5 : M), (d1 (op x5 x1) (d1 x1 x2 x3) x4) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(d1 h (d1 x1 x2 x3) x4), (e21 h x1 x2 x3 x4)⟩) (d1 (op x5 x1) (d1 x1 x2 x3) x4) x5 (e21 (op x5 x1) x1 x2 x3 x4)
  obtain ⟨d2, e44⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0 (d1 x1 x0 x0) x0) := ⟨fun x0 x1 => (d1 x0 (d1 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e44 x0 x1)) : (op (d2 x0 x1) x1) = (op (d1 x0 (d1 x1 x0 x0) x0) x1)).trans ((e21 x0 x1 x0 x0 x0) : (op (d1 x0 (d1 x1 x0 x0) x0) x1) = x0))
  have e47 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e44 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (d1 (op x0 x1) (d1 x1 (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((e43 x1 (op x0 x1) (op x0 x1) (op x0 x1) x0) : (d1 (op x0 x1) (d1 x1 (op x0 x1) (op x0 x1)) (op x0 x1)) = x0))
  have e57 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d2 x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e46 x0 (op x1 x3)).symm) : (d1 x0 x1 x2) = (d1 (op (d2 x0 (op x1 x3)) (op x1 x3)) x1 x2)).trans ((e17 (d2 x0 (op x1 x3)) x1 x3 x2) : (d1 (op (d2 x0 (op x1 x3)) (op x1 x3)) x1 x2) = (d2 x0 (op x1 x3))))
  have e119 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op x0 x1) x2 x3) = (d1 (op x0 x4) x2 x3) := fun x0 x1 x2 x3 x4 => ((((e10 x2 x3 (op x0 x1)).symm : (d1 (op x0 x1) x2 x3) = (op (op (op (op x2 x2) x2) (op x2 x3)) (op x0 x1))).trans ((e27 (op (op (op x2 x2) x2) (op x2 x3)) x0 x1 x4) : (op (op (op (op x2 x2) x2) (op x2 x3)) (op x0 x1)) = (op (op (op (op x2 x2) x2) (op x2 x3)) (op x0 x4)))).trans ((e10 x2 x3 (op x0 x4)) : (op (op (op (op x2 x2) x2) (op x2 x3)) (op x0 x4)) = (d1 (op x0 x4) x2 x3)))
  have e138 : ∀ (x1 x2 x3 x4 x5 : M), (op (d1 x5 x1 x4) (i1 x1 x2 x3)) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x1 x4)) (fun (h : M) => ⟨(op h (i1 x1 x2 x3)), (e41 h x1 x2 x3 x4)⟩) (op (d1 x5 x1 x4) (i1 x1 x2 x3)) x5 (e41 (d1 x5 x1 x4) x1 x2 x3 x4)
  obtain ⟨d3, e139⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (i1 x1 x0 x0)) := ⟨fun x0 x1 => (op x0 (i1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e141 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e139 x0 x1)) : (d1 (d3 x0 x1) x1 x2) = (d1 (op x0 (i1 x1 x0 x0)) x1 x2)).trans ((e41 x0 x1 x0 x0 x2) : (d1 (op x0 (i1 x1 x0 x0)) x1 x2) = x0))
  have e142 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => (((e139 (d1 x0 x1 x2) x1) : (d3 (d1 x0 x1 x2) x1) = (op (d1 x0 x1 x2) (i1 x1 (d1 x0 x1 x2) (d1 x0 x1 x2)))).trans ((e138 x1 (d1 x0 x1 x2) (d1 x0 x1 x2) x2 x0) : (op (d1 x0 x1 x2) (i1 x1 (d1 x0 x1 x2) (d1 x0 x1 x2))) = x0))
  have e150 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e141 x0 x1 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (d3 x0 x1) x1 x0) (op x1 x2))).trans ((e15 (d3 x0 x1) x1 x0 x2) : (op (d1 (d3 x0 x1) x1 x0) (op x1 x2)) = (d3 x0 x1)))
  have e151 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e141 x0 x1 x0).symm) : (i1 x0 x1 x2) = (i1 (d1 (d3 x0 x1) x1 x0) x1 x2)).trans ((e28 (d3 x0 x1) x1 x0 x2) : (i1 (d1 (d3 x0 x1) x1 x0) x1 x2) = (d3 x0 x1)))
  have e271 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e142 (op x0 x1) x0 x0).symm : (op x0 x1) = (d3 (d1 (op x0 x1) x0 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e119 x0 x2 x0 x0 x1).symm) : (d3 (d1 (op x0 x1) x0 x0) x0) = (d3 (d1 (op x0 x2) x0 x0) x0))).trans ((e142 (op x0 x2) x0 x0) : (d3 (d1 (op x0 x2) x0 x0) x0) = (op x0 x2)))
  have e279 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e271 x0 x2 x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 x2) x2)).trans ((e47 x0 x2) : (d2 (op x0 x2) x2) = x0))
  have e280 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => (((e271 x0 (op x2 x0) x1).symm : (op x0 x1) = (op x0 (op x2 x0))).trans ((e150 x0 x2 x0) : (op x0 (op x2 x0)) = (d3 x0 x2)))
  have e287 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 x1) x2 x3) = x0 := fun x0 x1 x2 x3 => (((e57 (op x0 x1) x2 x3 x0) : (d1 (op x0 x1) x2 x3) = (d2 (op x0 x1) (op x2 x0))).trans ((e279 x0 x1 (op x2 x0)) : (d2 (op x0 x1) (op x2 x0)) = x0))
  have e1021 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (d3 (op (op x1 x1) x1) x1) x0) := fun x0 x1 x2 => (((e35 x0 x1 x2 x0) : (d1 x0 x1 x2) = (op (i1 (op (op x1 x1) x1) x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e151 (op (op x1 x1) x1) x1 x0)) : (op (i1 (op (op x1 x1) x1) x1 x0) x0) = (op (d3 (op (op x1 x1) x1) x1) x0)))
  have e1025 : ∀ (x0 x1 : M), (d3 (d3 (op (op x0 x0) x0) x0) x1) = x1 := fun x0 x1 => ((((e150 (d3 (op (op x0 x0) x0) x0) x1 x0).symm : (d3 (d3 (op (op x0 x0) x0) x0) x1) = (op (d3 (op (op x0 x0) x0) x0) (op x1 x0))).trans ((e1021 (op x1 x0) x0 x0).symm : (op (d3 (op (op x0 x0) x0) x0) (op x1 x0)) = (d1 (op x1 x0) x0 x0))).trans ((e287 x1 x0 x0 x0) : (d1 (op x1 x0) x0 x0) = x1))
  have e1790 : ∀ (x0 x1 x2 : M), (op (d3 (op (op x0 x0) x0) x0) x1) = x2 := fun x0 x1 x2 => (((e280 (d3 (op (op x0 x0) x0) x0) x1 x2) : (op (d3 (op (op x0 x0) x0) x0) x1) = (d3 (d3 (op (op x0 x0) x0) x0) x2)).trans ((e1025 x0 x2) : (d3 (d3 (op (op x0 x0) x0) x0) x2) = x2))
  intro ua ub
  exact (e1790 ua ua ua).symm.trans (e1790 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x1 x2)) x0) (op x1 x3))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

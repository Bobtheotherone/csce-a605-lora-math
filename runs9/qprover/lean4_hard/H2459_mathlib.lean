import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 (op x2 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 (op x2 x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 (op x1 x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 (op x1 x0))) = x2)
    have s2_4 : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901) := (hyp : (op (op (op c910 c911) c910) c900) = (op (op (op c910 c911) c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op (op c910 c911) c910) c900) (op c910 c900)) (op c910 (op c911 c910)))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) (op c910 (op c911 c910)))) s2_4) : (op (op (op (op (op c910 c911) c910) c900) (op c910 c900)) (op c910 (op c911 c910))) = (op (op (op (op (op c910 c911) c910) c901) (op c910 c900)) (op c910 (op c911 c910))))).trans ((s2_3 c910 c911 c901 c900) : (op (op (op (op (op c910 c911) c910) c901) (op c910 c900)) (op c910 (op c911 c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x2) x1) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x2) x1) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 (op x1 x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 x3)) (op x0 (op x1 x0))) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x1) x0) x2) x0 x1) = x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x2) x1) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op (op x1 x2) x1) x0) x1 x2) = x0))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 (op x2 x1))) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) (op x1 (op x2 x1)))) (e11 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) (op x1 (op x2 x1))) = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 (op x2 x1)))).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 (op x2 x1))) = x0))
  have e23 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 (op x1 (op x2 x1))) x1 x2) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 (op x2 x1)))) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 x3)), (e22 h x1 x2 x3)⟩) (op (d1 (op x4 (op x1 (op x2 x1))) x1 x2) (op x1 x3)) x4 (e22 (op x4 (op x1 (op x2 x1))) x1 x2 x3)
  obtain ⟨d2, e24⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (d1 x0 x1 x2) (op x1 x0)) := ⟨fun x0 x1 x2 => (op (d1 x0 x1 x2) (op x1 x0)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) (op x1 x0)) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (d1 x0 x1 x2) (op x1 x0)) = (d2 x0 x1 x2))
  have e27 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => (((e24 (op x0 (op x1 (op x2 x1))) x1 x2) : (d2 (op x0 (op x1 (op x2 x1))) x1 x2) = (op (d1 (op x0 (op x1 (op x2 x1))) x1 x2) (op x1 (op x0 (op x1 (op x2 x1)))))).trans ((e23 x1 x2 (op x0 (op x1 (op x2 x1))) x0) : (op (d1 (op x0 (op x1 (op x2 x1))) x1 x2) (op x1 (op x0 (op x1 (op x2 x1))))) = x0))
  have e28 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 (op x1 (op x2 x1))) x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((e23 x1 x2 x3 x0) : (op (d1 (op x0 (op x1 (op x2 x1))) x1 x2) (op x1 x3)) = x0)
  obtain ⟨d3, e53⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op x0 (op x1 (op x2 x1))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op x2 x1))), fun x0 x1 x2 => rfl⟩
  have e54 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x1))) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e53 x0 x1 x2).symm : (op x0 (op x1 (op x2 x1))) = (d3 x0 x1 x2))
  have e55 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e53 x0 x1 x2)) : (d2 (d3 x0 x1 x2) x1 x2) = (d2 (op x0 (op x1 (op x2 x1))) x1 x2)).trans ((e27 x0 x1 x2) : (d2 (op x0 (op x1 (op x2 x1))) x1 x2) = x0))
  have e89 : ∀ (x0 x1 x2 x3 : M), (op (d1 (d3 x0 x1 x2) x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d1 h x1 x2) (op x1 x3))) (e54 x0 x1 x2).symm) : (op (d1 (d3 x0 x1 x2) x1 x2) (op x1 x3)) = (op (d1 (op x0 (op x1 (op x2 x1))) x1 x2) (op x1 x3))).trans ((e28 x0 x1 x2 x3) : (op (d1 (op x0 (op x1 (op x2 x1))) x1 x2) (op x1 x3)) = x0))
  have e90 : ∀ (x1 x2 x3 x4 : M), (d1 (d3 (op x4 (op x1 x3)) x1 x2) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x3))) (fun (h : M) => ⟨(d1 (d3 h x1 x2) x1 x2), (e89 h x1 x2 x3)⟩) (d1 (d3 (op x4 (op x1 x3)) x1 x2) x1 x2) x4 (e89 (op x4 (op x1 x3)) x1 x2 x3)
  obtain ⟨d4, e91⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (d3 x0 x1 x0) x1 x0) := ⟨fun x0 x1 => (d1 (d3 x0 x1 x0) x1 x0), fun x0 x1 => rfl⟩
  have e92 : ∀ (x0 x1 : M), (d1 (d3 x0 x1 x0) x1 x0) = (d4 x0 x1) := fun x0 x1 => ((e91 x0 x1).symm : (d1 (d3 x0 x1 x0) x1 x0) = (d4 x0 x1))
  have e93 : ∀ (x0 x1 x2 : M), (op (d4 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e91 x0 x1)) : (op (d4 x0 x1) (op x1 x2)) = (op (d1 (d3 x0 x1 x0) x1 x0) (op x1 x2))).trans ((e89 x0 x1 x0 x2) : (op (d1 (d3 x0 x1 x0) x1 x0) (op x1 x2)) = x0))
  have e94 : ∀ (x0 x1 x2 : M), (d4 (op x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((e91 (op x0 (op x1 x2)) x1) : (d4 (op x0 (op x1 x2)) x1) = (d1 (d3 (op x0 (op x1 x2)) x1 (op x0 (op x1 x2))) x1 (op x0 (op x1 x2)))).trans ((e90 x1 (op x0 (op x1 x2)) x2 x0) : (d1 (d3 (op x0 (op x1 x2)) x1 (op x0 (op x1 x2))) x1 (op x0 (op x1 x2))) = x0))
  have e95 : ∀ (x0 x1 x2 x3 : M), (d1 (d3 (op x0 (op x1 x2)) x1 x3) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e90 x1 x3 x2 x0) : (d1 (d3 (op x0 (op x1 x2)) x1 x3) x1 x3) = x0)
  have e114 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((e54 (d4 x0 x1) x1 x2).symm : (d3 (d4 x0 x1) x1 x2) = (op (d4 x0 x1) (op x1 (op x2 x1)))).trans ((e93 x0 x1 (op x2 x1)) : (op (d4 x0 x1) (op x1 (op x2 x1))) = x0))
  have e122 : ∀ (x0 x1 x2 : M), (op (d4 x0 (d4 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d4 x0 (d4 x1 x2)) h)) (e93 x1 x2 x0).symm) : (op (d4 x0 (d4 x1 x2)) x1) = (op (d4 x0 (d4 x1 x2)) (op (d4 x1 x2) (op x2 x0)))).trans ((e93 x0 (d4 x1 x2) (op x2 x0)) : (op (d4 x0 (d4 x1 x2)) (op (d4 x1 x2) (op x2 x0))) = x0))
  have e129 : ∀ (x0 x1 x2 x3 : M), (d4 (op x0 (d3 x1 x2 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d4 (op x0 h) x1)) (e54 x1 x2 x3).symm) : (d4 (op x0 (d3 x1 x2 x3)) x1) = (d4 (op x0 (op x1 (op x2 (op x3 x2)))) x1)).trans ((e94 x0 x1 (op x2 (op x3 x2))) : (d4 (op x0 (op x1 (op x2 (op x3 x2)))) x1) = x0))
  have e134 : ∀ (x0 x1 x2 : M), (d4 (op x0 x1) (d4 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (op x0 h) (d4 x1 x2))) (e93 x1 x2 x0).symm) : (d4 (op x0 x1) (d4 x1 x2)) = (d4 (op x0 (op (d4 x1 x2) (op x2 x0))) (d4 x1 x2))).trans ((e94 x0 (d4 x1 x2) (op x2 x0)) : (d4 (op x0 (op (d4 x1 x2) (op x2 x0))) (d4 x1 x2)) = x0))
  have e138 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (d4 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e114 x0 x1 x2).symm) : (d2 x0 x1 x2) = (d2 (d3 (d4 x0 x1) x1 x2) x1 x2)).trans ((e55 (d4 x0 x1) x1 x2) : (d2 (d3 (d4 x0 x1) x1 x2) x1 x2) = (d4 x0 x1)))
  have e152 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((((congrArg (fun (h : M) => (d1 h x1 x2)) (e114 x0 x1 x2).symm) : (d1 x0 x1 x2) = (d1 (d3 (d4 x0 x1) x1 x2) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (d3 h x1 x2) x1 x2)) (e138 x0 x1 x3).symm) : (d1 (d3 (d4 x0 x1) x1 x2) x1 x2) = (d1 (d3 (d2 x0 x1 x3) x1 x2) x1 x2))).trans ((congrArg (fun (h : M) => (d1 (d3 h x1 x2) x1 x2)) (e25 x0 x1 x3).symm) : (d1 (d3 (d2 x0 x1 x3) x1 x2) x1 x2) = (d1 (d3 (op (d1 x0 x1 x3) (op x1 x0)) x1 x2) x1 x2))).trans ((e95 (d1 x0 x1 x3) x1 x0 x2) : (d1 (d3 (op (d1 x0 x1 x3) (op x1 x0)) x1 x2) x1 x2) = (d1 x0 x1 x3)))
  have e192 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e152 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e12 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  obtain ⟨d5, e220⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (d3 x1 x0 x0)) := ⟨fun x0 x1 => (op x0 (d3 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e222 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e220 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op x0 (d3 x1 x0 x0)) x1)).trans ((e129 x0 x1 x0 x0) : (d4 (op x0 (d3 x1 x0 x0)) x1) = x0))
  have e231 : ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1 x2)) (e222 x0 x1).symm) : (d3 x0 x1 x2) = (d3 (d4 (d5 x0 x1) x1) x1 x2)).trans ((e114 (d5 x0 x1) x1 x2) : (d3 (d4 (d5 x0 x1) x1) x1 x2) = (d5 x0 x1)))
  have e232 : ∀ (x0 x1 x2 : M), (d5 x0 (d4 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e122 (d5 x0 (d4 x1 x2)) x1 x2).symm : (d5 x0 (d4 x1 x2)) = (op (d4 (d5 x0 (d4 x1 x2)) (d4 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e222 x0 (d4 x1 x2))) : (op (d4 (d5 x0 (d4 x1 x2)) (d4 x1 x2)) x1) = (op x0 x1)))
  have e278 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1 x0) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1 x0)) (e231 x0 x1 x0).symm) : (d1 (d5 x0 x1) x1 x0) = (d1 (d3 x0 x1 x0) x1 x0)).trans ((e92 x0 x1) : (d1 (d3 x0 x1 x0) x1 x0) = (d4 x0 x1)))
  have e280 : ∀ (x0 x1 x2 : M), (i1 (d4 x0 x1) x1 x2) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e278 x0 x1).symm) : (i1 (d4 x0 x1) x1 x2) = (i1 (d1 (d5 x0 x1) x1 x0) x1 x2)).trans ((e192 (d5 x0 x1) x1 x0 x2) : (i1 (d1 (d5 x0 x1) x1 x0) x1 x2) = (d5 x0 x1)))
  have e284 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x1) = (i1 x0 (d4 x1 x2) x3) := fun x0 x1 x2 x3 => ((((e232 (op x0 x1) x1 x2).symm : (op (op x0 x1) x1) = (d5 (op x0 x1) (d4 x1 x2))).trans ((e280 (op x0 x1) (d4 x1 x2) x3).symm : (d5 (op x0 x1) (d4 x1 x2)) = (i1 (d4 (op x0 x1) (d4 x1 x2)) (d4 x1 x2) x3))).trans ((congrArg (fun (h : M) => (i1 h (d4 x1 x2) x3)) (e134 x0 x1 x2)) : (i1 (d4 (op x0 x1) (d4 x1 x2)) (d4 x1 x2) x3) = (i1 x0 (d4 x1 x2) x3)))
  have e328 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 (d4 x1 x2) x3) x1) x1) = x0 := fun x0 x1 x2 x3 => (((e284 (d1 x0 (d4 x1 x2) x3) x1 x2 x0) : (op (op (d1 x0 (d4 x1 x2) x3) x1) x1) = (i1 (d1 x0 (d4 x1 x2) x3) (d4 x1 x2) x0)).trans ((e192 x0 (d4 x1 x2) x3 x0) : (i1 (d1 x0 (d4 x1 x2) x3) (d4 x1 x2) x0) = x0))
  have e378 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 x1) x1) (d4 x1 x2) x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h (d4 x1 x2) x3), (e328 h x1 x2 x3)⟩) (d1 (op (op x4 x1) x1) (d4 x1 x2) x3) x4 (e328 (op (op x4 x1) x1) x1 x2 x3)
  obtain ⟨d7, e379⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d1 x0 (d4 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (d4 x1 x0) x0), fun x0 x1 => rfl⟩
  have e382 : ∀ (x0 x1 : M), (d7 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e379 (op (op x0 x1) x1) x1) : (d7 (op (op x0 x1) x1) x1) = (d1 (op (op x0 x1) x1) (d4 x1 (op (op x0 x1) x1)) (op (op x0 x1) x1))).trans ((e378 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (d1 (op (op x0 x1) x1) (d4 x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) = x0))
  have e431 : ∀ (x0 x1 : M), (d7 (d1 x0 x0 x1) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d7 h x0)) (e11 x0 x1 x0).symm) : (d7 (d1 x0 x0 x1) x0) = (d7 (op (op (op x0 x1) x0) x0) x0)).trans ((e382 (op x0 x1) x0) : (d7 (op (op (op x0 x1) x0) x0) x0) = (op x0 x1)))
  have e590 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e431 x0 x1).symm : (op x0 x1) = (d7 (d1 x0 x0 x1) x0)).trans ((congrArg (fun (h : M) => (d7 h x0)) (e152 x0 x0 x2 x1).symm) : (d7 (d1 x0 x0 x1) x0) = (d7 (d1 x0 x0 x2) x0))).trans ((e431 x0 x2) : (d7 (d1 x0 x0 x2) x0) = (op x0 x2)))
  have e593 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x3 x1 x2) := fun x0 x1 x2 x3 => ((((e11 x1 x2 x0).symm : (d1 x0 x1 x2) = (op (op (op x1 x2) x1) x0)).trans ((e590 (op (op x1 x2) x1) x0 x3) : (op (op (op x1 x2) x1) x0) = (op (op (op x1 x2) x1) x3))).trans ((e11 x1 x2 x3) : (op (op (op x1 x2) x1) x3) = (d1 x3 x1 x2)))
  have e697 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e192 x0 x0 x0 x0).symm : x0 = (i1 (d1 x0 x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e593 x1 x0 x0 x0).symm) : (i1 (d1 x0 x0 x0) x0 x0) = (i1 (d1 x1 x0 x0) x0 x0))).trans ((e192 x1 x0 x0 x0) : (i1 (d1 x1 x0 x0) x0 x0) = x1))
  intro ua ub
  exact (e697 ua ua).symm.trans (e697 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x3)) (op x1 (op x2 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

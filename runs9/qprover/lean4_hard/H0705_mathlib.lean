import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op (op x2 x1) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op (op x2 x1) x0)) x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c911 c910) c900)) = (op c901 (op (op c911 c910) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 (op (op x2 x0) x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 (op (op x2 x0) x1)) x0))) = x1)
    have s2_4 : (op c900 (op (op c911 c910) c900)) = (op c901 (op (op c911 c910) c901)) := (hyp : (op c900 (op (op c911 c910) c900)) = (op c901 (op (op c911 c910) c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op c910 c910) (op c910 (op (op c900 (op (op c911 c910) c900)) c910)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op h c910)))) s2_4) : (op (op c910 c910) (op c910 (op (op c900 (op (op c911 c910) c900)) c910))) = (op (op c910 c910) (op c910 (op (op c901 (op (op c911 c910) c901)) c910))))).trans ((s2_3 c910 c901 c911) : (op (op c910 c910) (op c910 (op (op c901 (op (op c911 c910) c901)) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op x2 x1) (i1 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x2 x1) x0))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x2 x1) x0))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x2 x1) x0)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op x2 x1) x0)) x1 x2) x0 (e2 x1 x2 (op x0 (op (op x2 x1) x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 (op (op x2 x0) x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 (op (op x2 x0) x1)) x0))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x1 x2) x0)) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op (op x1 x2) x0)) x2 x1) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2 x1) (op (op x1 x2) (i1 x3 x2 x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x1)) (fun (h : M) => ⟨(op h (op (op x1 x2) h)), (e6 h x1 x2)⟩) (op (i1 x3 x2 x1) (op (op x1 x2) (i1 x3 x2 x1))) x3 (e6 (i1 x3 x2 x1) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op x0 (op (op x1 x2) x0)) x2 x1)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op (op x1 x2) x0)) x2 x1) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (i1 x0 x1 x2) (op (op x2 x1) (i1 x0 x1 x2)))).trans ((e7 x2 x1 x0) : (op (i1 x0 x1 x2) (op (op x2 x1) (i1 x0 x1 x2))) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (d1 x1 x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op h x0)))) (e9 x1 x2 x0).symm) : (op (op x0 x0) (op x0 (op (d1 x1 x2 x0) x0))) = (op (op x0 x0) (op x0 (op (op x1 (op (op x2 x0) x1)) x0)))).trans ((e4 x0 x1 x2) : (op (op x0 x0) (op x0 (op (op x1 (op (op x2 x0) x1)) x0))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op (op x0 x0) x3) x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2 x0) x0)), (e16 x0 h x2)⟩) (op x0 (op (d1 (op (op x0 x0) x3) x2 x0) x0)) x3 (e16 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0 x1) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0 x1) x1)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e18 x1 x0)) : (op (op x0 x0) (d2 x1 x0)) = (op (op x0 x0) (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e16 x0 x1 x1) : (op (op x0 x0) (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e18 (op (op x0 x0) x1) x0) : (d2 (op (op x0 x0) x1) x0) = (op x0 (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1) x0) x0))).trans ((e17 x0 (op (op x0 x0) x1) x1) : (op x0 (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1) x0) x0)) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 (op (op x0 x0) x1) x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op x0 (op (d1 (op (op x0 x0) x1) x2 x0) x0)) = x1)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d3 x0 x1))
  have e35 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = (d1 (d2 x0 x1) x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e20 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (op (op x1 x1) (d2 x0 x1)))).trans ((e9 (d2 x0 x1) x1 x1) : (op (d2 x0 x1) (op (op x1 x1) (d2 x0 x1))) = (d1 (d2 x0 x1) x1 x1)))
  obtain ⟨d4, e47⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d4 x1 x0) := fun x0 x1 => ((e47 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d4 x1 x0))
  have e67 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e48 x1 x0).symm) : (d2 (d4 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e21 x1 (op x1 x0)) : (d2 (op (op x1 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e81 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op x0 (op (d1 x3 x2 x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (d1 h x2 x0) x0))) (fun (h : M) => ⟨(op (op x0 x0) h), (e22 x0 h x2)⟩) (op (op x0 x0) (op x0 (op (d1 x3 x2 x0) x0))) x3 (e22 x0 (op x0 (op (d1 x3 x2 x0) x0)) x2)
  have e82 : ∀ (x0 x1 x2 : M), (d4 (op (d1 x0 x1 x2) x2) x2) = x0 := fun x0 x1 x2 => (((e48 x2 (op (d1 x0 x1 x2) x2)).symm : (d4 (op (d1 x0 x1 x2) x2) x2) = (op (op x2 x2) (op x2 (op (d1 x0 x1 x2) x2)))).trans ((e81 x2 x1 x0) : (op (op x2 x2) (op x2 (op (d1 x0 x1 x2) x2))) = x0))
  have e91 : ∀ (x1 x2 x3 : M), (op (d1 (d4 x3 x2) x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d4 h x2)) (fun (h : M) => ⟨(op (d1 h x1 x2) x2), (e82 h x1 x2)⟩) (op (d1 (d4 x3 x2) x1 x2) x2) x3 (e82 (d4 x3 x2) x1 x2)
  obtain ⟨d5, e92⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e93 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e25 x0 x1).symm : (d3 x0 x1) = (op (d1 x0 x0 x1) x1)).trans ((e92 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d5 x0 x1)))
  have e94 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e92 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d1 x0 x0 x1) x1) x1)).trans ((e82 x0 x0 x1) : (d4 (op (d1 x0 x0 x1) x1) x1) = x0))
  have e95 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e92 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op (d1 (d4 x0 x1) (d4 x0 x1) x1) x1)).trans ((e91 (d4 x0 x1) x1 x0) : (op (d1 (d4 x0 x1) (d4 x0 x1) x1) x1) = x0))
  have e97 : ∀ (x1 x2 x3 : M), (d1 (d4 (op x3 x2) x2) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d4 (op h x2) x2)) (fun (h : M) => ⟨(d1 h x1 x2), (e82 h x1 x2)⟩) (d1 (d4 (op x3 x2) x2) x1 x2) x3 (e82 (d4 (op x3 x2) x2) x1 x2)
  have e98 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x1) x2 x1) = x0 := fun x0 x1 x2 => ((e97 x2 x1 x0) : (d1 (d4 (op x0 x1) x1) x2 x1) = x0)
  have e99 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d4 (op x0 x1) x1) := fun x0 x1 x2 => (((e82 (i1 x0 x1 x2) x2 x1).symm : (i1 x0 x1 x2) = (d4 (op (d1 (i1 x0 x1 x2) x2 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d4 (op h x1) x1)) (e11 x0 x1 x2)) : (d4 (op (d1 (i1 x0 x1 x2) x2 x1) x1) x1) = (d4 (op x0 x1) x1)))
  have e103 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d5 x0 x2) := fun x0 x1 x2 => (((e95 (op (d1 x0 x1 x2) x2) x2).symm : (op (d1 x0 x1 x2) x2) = (d5 (d4 (op (d1 x0 x1 x2) x2) x2) x2)).trans ((congrArg (fun (h : M) => (d5 h x2)) (e82 x0 x1 x2)) : (d5 (d4 (op (d1 x0 x1 x2) x2) x2) x2) = (d5 x0 x2)))
  have e110 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((((e98 (d1 x0 x0 x1) x1 x2).symm : (d1 x0 x0 x1) = (d1 (d4 (op (d1 x0 x0 x1) x1) x1) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x2 x1)) (e25 x0 x1)) : (d1 (d4 (op (d1 x0 x0 x1) x1) x1) x2 x1) = (d1 (d4 (d3 x0 x1) x1) x2 x1))).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x2 x1)) (e93 x0 x1)) : (d1 (d4 (d3 x0 x1) x1) x2 x1) = (d1 (d4 (d5 x0 x1) x1) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e94 x0 x1)) : (d1 (d4 (d5 x0 x1) x1) x2 x1) = (d1 x0 x2 x1)))
  have e113 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e82 x0 x3 x2).symm) : (d1 x0 x1 x2) = (d1 (d4 (op (d1 x0 x3 x2) x2) x2) x1 x2)).trans ((e98 (d1 x0 x3 x2) x2 x1) : (d1 (d4 (op (d1 x0 x3 x2) x2) x2) x1 x2) = (d1 x0 x3 x2)))
  have e122 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e113 x0 x3 x2 x1).symm) : (i1 (d1 x0 x1 x2) x2 x3) = (i1 (d1 x0 x3 x2) x2 x3)).trans ((e10 x0 x3 x2) : (i1 (d1 x0 x3 x2) x2 x3) = x0))
  have e135 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 x1 x2) x1) = (op x1 (op x0 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e99 x0 x1 x2)) : (d2 (i1 x0 x1 x2) x1) = (d2 (d4 (op x0 x1) x1) x1)).trans ((e67 (op x0 x1) x1) : (d2 (d4 (op x0 x1) x1) x1) = (op x1 (op x0 x1))))
  have e153 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x0) = (d1 (d2 x0 x1) x2 x1) := fun x0 x1 x2 => (((e35 x0 x1) : (op (d2 x0 x1) x0) = (d1 (d2 x0 x1) x1 x1)).trans ((e113 (d2 x0 x1) x1 x1 x2) : (d1 (d2 x0 x1) x1 x1) = (d1 (d2 x0 x1) x2 x1)))
  have e154 : ∀ (x0 x1 x2 : M), (i1 (op (d2 x0 x1) x0) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e35 x0 x1)) : (i1 (op (d2 x0 x1) x0) x1 x2) = (i1 (d1 (d2 x0 x1) x1 x1) x1 x2)).trans ((e122 (d2 x0 x1) x1 x1 x2) : (i1 (d1 (d2 x0 x1) x1 x1) x1 x2) = (d2 x0 x1)))
  have e176 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d1 x1 x1 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (d2 h x1)) (e154 x0 x1 x0).symm) : (d2 (d2 x0 x1) x1) = (d2 (i1 (op (d2 x0 x1) x0) x1 x0) x1)).trans ((e135 (op (d2 x0 x1) x0) x1 x0) : (d2 (i1 (op (d2 x0 x1) x0) x1 x0) x1) = (op x1 (op (op (d2 x0 x1) x0) x1)))).trans ((e9 x1 (d2 x0 x1) x0) : (op x1 (op (op (d2 x0 x1) x0) x1)) = (d1 x1 (d2 x0 x1) x0))).trans ((e110 x1 x0 (d2 x0 x1)).symm : (d1 x1 (d2 x0 x1) x0) = (d1 x1 x1 x0)))
  have e177 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x0 x0 x1)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e176 x1 x0).symm) : (op (op x0 x0) (d1 x0 x0 x1)) = (op (op x0 x0) (d2 (d2 x1 x0) x0))).trans ((e20 x0 (d2 x1 x0)) : (op (op x0 x0) (d2 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e194 : ∀ (x0 x1 : M), (d2 x0 (d2 x1 x0)) = (d4 x1 (d2 x1 x0)) := fun x0 x1 => ((((e177 (d2 x1 x0) x0).symm : (d2 x0 (d2 x1 x0)) = (op (op (d2 x1 x0) (d2 x1 x0)) (d1 (d2 x1 x0) (d2 x1 x0) x0))).trans ((congrArg (fun (h : M) => (op (op (d2 x1 x0) (d2 x1 x0)) h)) (e153 x1 x0 (d2 x1 x0)).symm) : (op (op (d2 x1 x0) (d2 x1 x0)) (d1 (d2 x1 x0) (d2 x1 x0) x0)) = (op (op (d2 x1 x0) (d2 x1 x0)) (op (d2 x1 x0) x1)))).trans ((e48 (d2 x1 x0) x1) : (op (op (d2 x1 x0) (d2 x1 x0)) (op (d2 x1 x0) x1)) = (d4 x1 (d2 x1 x0))))
  have e198 : ∀ (x0 x1 : M), (d4 (op (op x0 x0) x1) x1) = (d2 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 (op (op x0 x0) x1) h)) (e21 x0 x1).symm) : (d4 (op (op x0 x0) x1) x1) = (d4 (op (op x0 x0) x1) (d2 (op (op x0 x0) x1) x0))).trans ((e194 x0 (op (op x0 x0) x1)).symm : (d4 (op (op x0 x0) x1) (d2 (op (op x0 x0) x1) x0)) = (d2 x0 (d2 (op (op x0 x0) x1) x0)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e21 x0 x1)) : (d2 x0 (d2 (op (op x0 x0) x1) x0)) = (d2 x0 x1)))
  have e210 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (d2 x0 x1) x2 x1) := fun x0 x1 x2 => (((e98 (op x0 x0) x1 x2).symm : (op x0 x0) = (d1 (d4 (op (op x0 x0) x1) x1) x2 x1)).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e198 x0 x1)) : (d1 (d4 (op (op x0 x0) x1) x1) x2 x1) = (d1 (d2 x0 x1) x2 x1)))
  have e230 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = (op x0 x0) := fun x0 x1 => (((e35 x0 x1) : (op (d2 x0 x1) x0) = (d1 (d2 x0 x1) x1 x1)).trans ((e210 x0 x1 x1).symm : (d1 (d2 x0 x1) x1 x1) = (op x0 x0)))
  have e240 : ∀ (x0 x1 : M), (d2 x0 x1) = x0 := fun x0 x1 => ((((e98 (d2 x0 x1) x0 x0).symm : (d2 x0 x1) = (d1 (d4 (op (d2 x0 x1) x0) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (d4 h x0) x0 x0)) (e230 x0 x1)) : (d1 (d4 (op (d2 x0 x1) x0) x0) x0 x0) = (d1 (d4 (op x0 x0) x0) x0 x0))).trans ((e98 x0 x0 x0) : (d1 (d4 (op x0 x0) x0) x0 x0) = x0))
  have e246 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e240 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d2 x1 x0))).trans ((e20 x0 x1) : (op (op x0 x0) (d2 x1 x0)) = x1))
  have e248 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x0 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e246 x1 x0).symm) : (op x0 x0) = (op x0 (op (op x1 x1) x0))).trans ((e9 x0 x1 x1) : (op x0 (op (op x1 x1) x0)) = (d1 x0 x1 x1)))
  have e265 : ∀ (x0 x1 : M), (d5 x0 x1) = x1 := fun x0 x1 => ((((e103 x0 x1 x1).symm : (d5 x0 x1) = (op (d1 x0 x1 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e248 x0 x1).symm) : (op (d1 x0 x1 x1) x1) = (op (op x0 x0) x1))).trans ((e246 x0 x1) : (op (op x0 x0) x1) = x1))
  have e270 : ∀ (x0 x1 : M), (d4 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e265 x1 x0).symm) : (d4 x0 x0) = (d4 (d5 x1 x0) x0)).trans ((e94 x1 x0) : (d4 (d5 x1 x0) x0) = x1))
  intro ua ub
  exact (e270 ua ua).symm.trans (e270 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op (op x2 x1) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

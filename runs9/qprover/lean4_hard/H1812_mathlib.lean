import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x1)) x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x1)) x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c900 (op c911 c910)) c900) = (op (op c901 (op c911 c910)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) (op x0 x0)) = x1)
    have s2_4 : (op (op c900 (op c911 c910)) c900) = (op (op c901 (op c911 c910)) c901) := (hyp : (op (op c900 (op c911 c910)) c900) = (op (op c901 (op c911 c910)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op c910 (op (op c900 (op c911 c910)) c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op c910 h) c910) (op c910 c910))) s2_4) : (op (op (op c910 (op (op c900 (op c911 c910)) c900)) c910) (op c910 c910)) = (op (op (op c910 (op (op c901 (op c911 c910)) c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c901 c911) : (op (op (op c910 (op (op c901 (op c911 c910)) c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) (op x2 x1)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x2 x1)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x2 x1)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x2 x1)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x0 (op x2 x1)) x0) x1 x2) x0 (e2 x1 x2 (op (op x0 (op x2 x1)) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) (op x0 x0)) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x1 x2)) x0) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op (op x0 (op x1 x2)) x0) x2 x1) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x2 x1) (op x1 x2)) (i1 x3 x2 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x1)) (fun (h : M) => ⟨(op (op h (op x1 x2)) h), (e6 h x1 x2)⟩) (op (op (i1 x3 x2 x1) (op x1 x2)) (i1 x3 x2 x1)) x3 (e6 (i1 x3 x2 x1) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 (op x1 x2)) x0) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op (op x0 (op x1 x2)) x0) x2 x1)).trans ((e6 x0 x1 x2) : (i1 (op (op x0 (op x1 x2)) x0) x2 x1) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (op (i1 x0 x1 x2) (op x2 x1)) (i1 x0 x1 x2))).trans ((e7 x2 x1 x0) : (op (op (i1 x0 x1 x2) (op x2 x1)) (i1 x0 x1 x2)) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x2 x0)) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) (op x0 x0))) (e9 x1 x2 x0).symm) : (op (op (op x0 (d1 x1 x2 x0)) x0) (op x0 x0)) = (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) (op x0 x0))).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) (op x0 x0)) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op x3 (op x0 x0)) x2 x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (d1 h x2 x0)) x0), (e16 x0 h x2)⟩) (op (op x0 (d1 (op x3 (op x0 x0)) x2 x0)) x0) x3 (e16 x0 (op x3 (op x0 x0)) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x0 x1)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x0 x1)) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e18 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op x1 (d1 x0 x0 x1)) x1) (op x1 x1))).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x0 x1)) x1) (op x1 x1)) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e18 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (op x1 (d1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x1)) x1)).trans ((e17 x1 (op x0 (op x1 x1)) x0) : (op (op x1 (d1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x1)) x1) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 (op x1 (op x0 x0)) x2 x0)) x0) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op (op x0 (d1 (op x1 (op x0 x0)) x2 x0)) x0) = x1)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x0 x1)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1 x0)) = (d3 x1 x0) := fun x0 x1 => ((e24 x1 x0).symm : (op x0 (d1 x1 x1 x0)) = (d3 x1 x0))
  have e35 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d1 (d2 x0 x1) x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e20 x0 x1).symm) : (op x0 (d2 x0 x1)) = (op (op (d2 x0 x1) (op x1 x1)) (d2 x0 x1))).trans ((e9 (d2 x0 x1) x1 x1) : (op (op (d2 x0 x1) (op x1 x1)) (d2 x0 x1)) = (d1 (d2 x0 x1) x1 x1)))
  obtain ⟨d4, e47⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e47 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d4 x0 x1))
  have e67 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e48 x0 x1).symm) : (d2 (d4 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x1)) x1)).trans ((e21 (op x0 x1) x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e81 : ∀ (x0 x2 x3 : M), (op (op (op x0 (d1 x3 x2 x0)) x0) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (d1 h x2 x0)) x0)) (fun (h : M) => ⟨(op h (op x0 x0)), (e22 x0 h x2)⟩) (op (op (op x0 (d1 x3 x2 x0)) x0) (op x0 x0)) x3 (e22 x0 (op (op x0 (d1 x3 x2 x0)) x0) x2)
  have e82 : ∀ (x0 x1 x2 : M), (d4 (op x0 (d1 x1 x2 x0)) x0) = x1 := fun x0 x1 x2 => (((e48 (op x0 (d1 x1 x2 x0)) x0).symm : (d4 (op x0 (d1 x1 x2 x0)) x0) = (op (op (op x0 (d1 x1 x2 x0)) x0) (op x0 x0))).trans ((e81 x0 x2 x1) : (op (op (op x0 (d1 x1 x2 x0)) x0) (op x0 x0)) = x1))
  have e91 : ∀ (x0 x2 x3 : M), (op x0 (d1 (d4 x3 x0) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 h x0)) (fun (h : M) => ⟨(op x0 (d1 h x2 x0)), (e82 x0 h x2)⟩) (op x0 (d1 (d4 x3 x0) x2 x0)) x3 (e82 x0 (d4 x3 x0) x2)
  obtain ⟨d5, e92⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x1 (d1 x0 x0 x1)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e93 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e25 x1 x0).symm : (d3 x0 x1) = (op x1 (d1 x0 x0 x1))).trans ((e92 x0 x1).symm : (op x1 (d1 x0 x0 x1)) = (d5 x0 x1)))
  have e94 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e92 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op x1 (d1 x0 x0 x1)) x1)).trans ((e82 x1 x0 x0) : (d4 (op x1 (d1 x0 x0 x1)) x1) = x0))
  have e95 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e92 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op x1 (d1 (d4 x0 x1) (d4 x0 x1) x1))).trans ((e91 x1 (d4 x0 x1) x0) : (op x1 (d1 (d4 x0 x1) (d4 x0 x1) x1)) = x0))
  have e97 : ∀ (x0 x2 x3 : M), (d1 (d4 (op x0 x3) x0) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x2 x0), (e82 x0 h x2)⟩) (d1 (d4 (op x0 x3) x0) x2 x0) x3 (e82 x0 (d4 (op x0 x3) x0) x2)
  have e98 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x0) x2 x0) = x1 := fun x0 x1 x2 => ((e97 x0 x2 x1) : (d1 (d4 (op x0 x1) x0) x2 x0) = x1)
  have e99 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d4 (op x1 x0) x1) := fun x0 x1 x2 => (((e82 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (d4 (op x1 (d1 (i1 x0 x1 x2) x2 x1)) x1)).trans ((congrArg (fun (h : M) => (d4 (op x1 h) x1)) (e11 x0 x1 x2)) : (d4 (op x1 (d1 (i1 x0 x1 x2) x2 x1)) x1) = (d4 (op x1 x0) x1)))
  have e103 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2 x0)) = (d5 x1 x0) := fun x0 x1 x2 => (((e95 (op x0 (d1 x1 x2 x0)) x0).symm : (op x0 (d1 x1 x2 x0)) = (d5 (d4 (op x0 (d1 x1 x2 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e82 x0 x1 x2)) : (d5 (d4 (op x0 (d1 x1 x2 x0)) x0) x0) = (d5 x1 x0)))
  have e110 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((((e98 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (d4 (op x1 (d1 x0 x0 x1)) x1) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x2 x1)) (e25 x1 x0)) : (d1 (d4 (op x1 (d1 x0 x0 x1)) x1) x2 x1) = (d1 (d4 (d3 x0 x1) x1) x2 x1))).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x2 x1)) (e93 x0 x1)) : (d1 (d4 (d3 x0 x1) x1) x2 x1) = (d1 (d4 (d5 x0 x1) x1) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e94 x0 x1)) : (d1 (d4 (d5 x0 x1) x1) x2 x1) = (d1 x0 x2 x1)))
  have e113 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e82 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (d4 (op x2 (d1 x0 x3 x2)) x2) x1 x2)).trans ((e98 x2 (d1 x0 x3 x2) x1) : (d1 (d4 (op x2 (d1 x0 x3 x2)) x2) x1 x2) = (d1 x0 x3 x2)))
  have e121 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e110 x0 x1 x2)) : (i1 (d1 x0 x0 x1) x1 x2) = (i1 (d1 x0 x2 x1) x1 x2)).trans ((e10 x0 x2 x1) : (i1 (d1 x0 x2 x1) x1 x2) = x0))
  have e122 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e113 x0 x3 x2 x1).symm) : (i1 (d1 x0 x1 x2) x2 x3) = (i1 (d1 x0 x3 x2) x2 x3)).trans ((e10 x0 x3 x2) : (i1 (d1 x0 x3 x2) x2 x3) = x0))
  have e123 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x3 x1) = x0 := fun x0 x1 x2 x3 => (((e113 (i1 x0 x1 x2) x2 x1 x3).symm : (d1 (i1 x0 x1 x2) x3 x1) = (d1 (i1 x0 x1 x2) x2 x1)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x2 x1) = x0))
  have e126 : ∀ (x1 x2 x3 : M), (d1 (i1 x3 x1 x2) (i1 x3 x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(d1 h h x1), (e121 h x1 x2)⟩) (d1 (i1 x3 x1 x2) (i1 x3 x1 x2) x1) x3 (e121 (i1 x3 x1 x2) x1 x2)
  have e127 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) (i1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => ((e126 x1 x2 x0) : (d1 (i1 x0 x1 x2) (i1 x0 x1 x2) x1) = x0)
  have e128 : ∀ (x0 x1 x2 : M), (d5 (i1 x0 x1 x2) x1) = (op x1 x0) := fun x0 x1 x2 => ((((e93 (i1 x0 x1 x2) x1).symm : (d5 (i1 x0 x1 x2) x1) = (d3 (i1 x0 x1 x2) x1)).trans ((e25 x1 (i1 x0 x1 x2)).symm : (d3 (i1 x0 x1 x2) x1) = (op x1 (d1 (i1 x0 x1 x2) (i1 x0 x1 x2) x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e127 x0 x1 x2)) : (op x1 (d1 (i1 x0 x1 x2) (i1 x0 x1 x2) x1)) = (op x1 x0)))
  have e135 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 x1 x2) x1) = (op (op x1 x0) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e99 x0 x1 x2)) : (d2 (i1 x0 x1 x2) x1) = (d2 (d4 (op x1 x0) x1) x1)).trans ((e67 (op x1 x0) x1) : (d2 (d4 (op x1 x0) x1) x1) = (op (op x1 x0) x1)))
  have e153 : ∀ (x0 x1 x2 : M), (op x0 (d2 x0 x1)) = (d1 (d2 x0 x1) x2 x1) := fun x0 x1 x2 => (((e35 x0 x1) : (op x0 (d2 x0 x1)) = (d1 (d2 x0 x1) x1 x1)).trans ((e113 (d2 x0 x1) x1 x1 x2) : (d1 (d2 x0 x1) x1 x1) = (d1 (d2 x0 x1) x2 x1)))
  have e154 : ∀ (x0 x1 x2 : M), (i1 (op x0 (d2 x0 x1)) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e35 x0 x1)) : (i1 (op x0 (d2 x0 x1)) x1 x2) = (i1 (d1 (d2 x0 x1) x1 x1) x1 x2)).trans ((e122 (d2 x0 x1) x1 x1 x2) : (i1 (d1 (d2 x0 x1) x1 x1) x1 x2) = (d2 x0 x1)))
  have e176 : ∀ (x0 x1 : M), (d1 x0 x1 (d2 x1 x0)) = (d2 (d2 x1 x0) x0) := fun x0 x1 => ((((e9 x0 x1 (d2 x1 x0)).symm : (d1 x0 x1 (d2 x1 x0)) = (op (op x0 (op x1 (d2 x1 x0))) x0)).trans ((e135 (op x1 (d2 x1 x0)) x0 x0).symm : (op (op x0 (op x1 (d2 x1 x0))) x0) = (d2 (i1 (op x1 (d2 x1 x0)) x0 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e154 x1 x0 x0)) : (d2 (i1 (op x1 (d2 x1 x0)) x0 x0) x0) = (d2 (d2 x1 x0) x0)))
  have e177 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d2 x1 x0) := fun x0 x1 => (((((e110 x0 x1 (op x1 (op x0 x0))) : (d1 x0 x0 x1) = (d1 x0 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d1 x0 (op x1 (op x0 x0)) h)) (e21 x1 x0).symm) : (d1 x0 (op x1 (op x0 x0)) x1) = (d1 x0 (op x1 (op x0 x0)) (d2 (op x1 (op x0 x0)) x0)))).trans ((e176 x0 (op x1 (op x0 x0))) : (d1 x0 (op x1 (op x0 x0)) (d2 (op x1 (op x0 x0)) x0)) = (d2 (d2 (op x1 (op x0 x0)) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e21 x1 x0)) : (d2 (d2 (op x1 (op x0 x0)) x0) x0) = (d2 x1 x0)))
  have e186 : ∀ (x0 x1 : M), (d2 x0 (d4 (op x0 x1) x0)) = x1 := fun x0 x1 => (((e177 (d4 (op x0 x1) x0) x0).symm : (d2 x0 (d4 (op x0 x1) x0)) = (d1 (d4 (op x0 x1) x0) (d4 (op x0 x1) x0) x0)).trans ((e98 x0 x1 (d4 (op x0 x1) x0)) : (d1 (d4 (op x0 x1) x0) (d4 (op x0 x1) x0) x0) = x1))
  have e188 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x0 x2)) (e177 x1 x0).symm) : (i1 (d2 x0 x1) x0 x2) = (i1 (d1 x1 x1 x0) x0 x2)).trans ((e122 x1 x1 x0 x2) : (i1 (d1 x1 x1 x0) x0 x2) = x1))
  have e189 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 x1 x0 x2)) = x1 := fun x0 x1 x2 => (((e177 (i1 x1 x0 x2) x0).symm : (d2 x0 (i1 x1 x0 x2)) = (d1 (i1 x1 x0 x2) (i1 x1 x0 x2) x0)).trans ((e123 x1 x0 x2 (i1 x1 x0 x2)) : (d1 (i1 x1 x0 x2) (i1 x1 x0 x2) x0) = x1))
  have e190 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e177 x1 x0).symm) : (op x0 (d2 x0 x1)) = (op x0 (d1 x1 x1 x0))).trans ((e103 x0 x1 x1) : (op x0 (d1 x1 x1 x0)) = (d5 x1 x0)))
  have e191 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d2 x1 (d2 x0 x1)) := fun x0 x1 => (((e153 x0 x1 (d2 x0 x1)) : (op x0 (d2 x0 x1)) = (d1 (d2 x0 x1) (d2 x0 x1) x1)).trans ((e177 (d2 x0 x1) x1) : (d1 (d2 x0 x1) (d2 x0 x1) x1) = (d2 x1 (d2 x0 x1))))
  have e237 : ∀ (x0 x1 : M), (d2 x0 (d2 x1 x0)) = (d5 x0 x1) := fun x0 x1 => (((e191 x1 x0).symm : (d2 x0 (d2 x1 x0)) = (op x1 (d2 x1 x0))).trans ((e190 x1 x0) : (op x1 (d2 x1 x0)) = (d5 x0 x1)))
  have e243 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 x1 x2) x0) = (op x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 (i1 x0 x1 x2) h)) (e189 x1 x0 x2).symm) : (d2 (i1 x0 x1 x2) x0) = (d2 (i1 x0 x1 x2) (d2 x1 (i1 x0 x1 x2)))).trans ((e237 (i1 x0 x1 x2) x1) : (d2 (i1 x0 x1 x2) (d2 x1 (i1 x0 x1 x2))) = (d5 (i1 x0 x1 x2) x1))).trans ((e128 x0 x1 x2) : (d5 (i1 x0 x1 x2) x1) = (op x1 x0)))
  have e249 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d4 x1 x0) := fun x0 x1 x2 => ((((e20 (i1 x0 x1 x2) x0).symm : (i1 x0 x1 x2) = (op (d2 (i1 x0 x1 x2) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e243 x0 x1 x2)) : (op (d2 (i1 x0 x1 x2) x0) (op x0 x0)) = (op (op x1 x0) (op x0 x0)))).trans ((e48 x1 x0) : (op (op x1 x0) (op x0 x0)) = (d4 x1 x0)))
  have e251 : ∀ (x0 : M), (op (op x0 x0) x0) = (op x0 x0) := fun x0 => (((e135 x0 x0 x0).symm : (op (op x0 x0) x0) = (d2 (i1 x0 x0 x0) x0)).trans ((e243 x0 x0 x0) : (d2 (i1 x0 x0 x0) x0) = (op x0 x0)))
  have e256 : ∀ (x0 x1 : M), (d4 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((e249 (d2 x0 x1) x0 x0).symm : (d4 x0 (d2 x0 x1)) = (i1 (d2 x0 x1) x0 x0)).trans ((e188 x0 x1 x0) : (i1 (d2 x0 x1) x0 x0) = x1))
  have e257 : ∀ (x0 x2 : M), (d2 x0 (d4 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d2 x0 h), (e256 x0 h)⟩) (d2 x0 (d4 x0 x2)) x2 (e256 x0 (d4 x0 x2))
  have e258 : ∀ (x0 x1 : M), (d2 x0 (d4 x0 x1)) = x1 := fun x0 x1 => ((e257 x0 x1) : (d2 x0 (d4 x0 x1)) = x1)
  have e283 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e258 (op x0 x0) (op x0 x0)).symm : (op x0 x0) = (d2 (op x0 x0) (d4 (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d2 (op x0 x0) (d4 h (op x0 x0)))) (e251 x0).symm) : (d2 (op x0 x0) (d4 (op x0 x0) (op x0 x0))) = (d2 (op x0 x0) (d4 (op (op x0 x0) x0) (op x0 x0))))).trans ((e186 (op x0 x0) x0) : (d2 (op x0 x0) (d4 (op (op x0 x0) x0) (op x0 x0))) = x0))
  have e289 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e283 x1).symm) : (op (d2 x0 x1) x1) = (op (d2 x0 x1) (op x1 x1))).trans ((e20 x0 x1) : (op (d2 x0 x1) (op x1 x1)) = x0))
  have e290 : ∀ (x1 x2 : M), (d2 (op x2 x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(d2 h x1), (e289 h x1)⟩) (d2 (op x2 x1) x1) x2 (e289 (op x2 x1) x1)
  have e291 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e290 x1 x0) : (d2 (op x0 x1) x1) = x0)
  have e296 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 (d2 x0 x1) h)) (e256 x0 x1).symm) : (d2 (d2 x0 x1) x1) = (d2 (d2 x0 x1) (d4 x0 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (d2 (d2 x0 x1) (d4 h (d2 x0 x1)))) (e289 x0 x1).symm) : (d2 (d2 x0 x1) (d4 x0 (d2 x0 x1))) = (d2 (d2 x0 x1) (d4 (op (d2 x0 x1) x1) (d2 x0 x1))))).trans ((e186 (d2 x0 x1) x1) : (d2 (d2 x0 x1) (d4 (op (d2 x0 x1) x1) (d2 x0 x1))) = x1))
  have e307 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e291 x0 x1).symm : x0 = (d2 (op x0 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e67 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (d2 (d4 x0 x1) x1) x1))).trans ((e296 (d4 x0 x1) x1) : (d2 (d2 (d4 x0 x1) x1) x1) = x1))
  intro ua ub
  exact (e307 ua ua).symm.trans (e307 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x1)) x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x3)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x3)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) x1) x0) (op x0 x3)) (op x0 x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op (op x0 x1) x2) x1) x0) (op x0 x3)) (op x0 x0)) = x1)
    have s2_4 : (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901) := (hyp : (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911 c900).symm : c900 = (op (op (op (op (op (op c910 c900) c911) c900) c910) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op h c910) (op c910 c900)) (op c910 c910))) s2_4) : (op (op (op (op (op (op c910 c900) c911) c900) c910) (op c910 c900)) (op c910 c910)) = (op (op (op (op (op (op c910 c901) c911) c901) c910) (op c910 c900)) (op c910 c910)))).trans ((s2_3 c910 c901 c911 c900) : (op (op (op (op (op (op c910 c901) c911) c901) c910) (op c910 c900)) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (i1 x3 x1 x2)) x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x0) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x0) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x0) x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x0) x2) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x0) x2) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) x1) x0) (op x0 x3)) (op x0 x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op (op x0 x1) x2) x1) x0) (op x0 x3)) (op x0 x0)) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x2) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op (op x0 x1) x2) x1) x0 x2) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op x0 (i1 x3 x0 x2)) x2) (i1 x3 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op (op x0 h) x2) h), (e6 x0 h x2)⟩) (op (op (op x0 (i1 x3 x0 x2)) x2) (i1 x3 x0 x2)) x3 (e6 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x0) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x0) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op x0 x1) x2) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x0) x2) x0) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op (op x1 x0) x2) x0) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 (i1 x0 x1 x2)) x2) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op (op x1 (i1 x0 x1 x2)) x2) (i1 x0 x1 x2)) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d1 x2 (op x1 x0) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e9 x1 x0 x2).symm) : (op (d1 x0 x1 x2) x2) = (op (op (op (op x1 x0) x2) x0) x2)).trans ((e9 (op x1 x0) x2 x0) : (op (op (op (op x1 x0) x2) x0) x2) = (d1 x2 (op x1 x0) x0)))
  have e54 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2) x1) (op x1 x3)) (op x1 x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 x3)) (op x1 x1))) (e9 x1 x0 x2).symm) : (op (op (op (d1 x0 x1 x2) x1) (op x1 x3)) (op x1 x1)) = (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x3)) (op x1 x1))).trans ((e4 x1 x0 x2 x3) : (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x3)) (op x1 x1)) = x0))
  have e55 : ∀ (x1 x2 x3 x4 : M), (op (op (d1 (op x4 (op x1 x1)) x1 x2) x1) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (op (d1 h x1 x2) x1) (op x1 x3)), (e54 h x1 x2 x3)⟩) (op (op (d1 (op x4 (op x1 x1)) x1 x2) x1) (op x1 x3)) x4 (e54 (op x4 (op x1 x1)) x1 x2 x3)
  obtain ⟨d2, e56⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e57 : ∀ (x0 x1 : M), (op (op (d1 x0 x1 x0) x1) (op x1 x0)) = (d2 x0 x1) := fun x0 x1 => ((e56 x0 x1).symm : (op (op (d1 x0 x1 x0) x1) (op x1 x0)) = (d2 x0 x1))
  have e58 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e56 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (d1 x0 x1 x0) x1) (op x1 x0)) (op x1 x1))).trans ((e54 x0 x1 x0 x0) : (op (op (op (d1 x0 x1 x0) x1) (op x1 x0)) (op x1 x1)) = x0))
  have e59 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e56 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1) (op x1 (op x0 (op x1 x1))))).trans ((e55 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1) (op x1 (op x0 (op x1 x1)))) = x0))
  have e60 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 (op x0 (op x1 x1)) x1 x2) x1) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((e55 x1 x2 x3 x0) : (op (op (d1 (op x0 (op x1 x1)) x1 x2) x1) (op x1 x3)) = x0)
  have e61 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op (op x4 (op x1 x3)) (op x1 x1)) x1 x2) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) (op x1 x1))) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e54 h x1 x2 x3)⟩) (op (d1 (op (op x4 (op x1 x3)) (op x1 x1)) x1 x2) x1) x4 (e54 (op (op x4 (op x1 x3)) (op x1 x1)) x1 x2 x3)
  have e62 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op (op x0 (op x1 x2)) (op x1 x1)) x1 x3) x1) = x0 := fun x0 x1 x2 x3 => ((e61 x1 x3 x2 x0) : (op (d1 (op (op x0 (op x1 x2)) (op x1 x1)) x1 x3) x1) = x0)
  have e63 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op (op x4 x1) (op x1 x3)) (op x1 x1)) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op h x1) (op x1 x3)) (op x1 x1))) (fun (h : M) => ⟨(d1 h x1 x2), (e54 h x1 x2 x3)⟩) (d1 (op (op (op x4 x1) (op x1 x3)) (op x1 x1)) x1 x2) x4 (e54 (op (op (op x4 x1) (op x1 x3)) (op x1 x1)) x1 x2 x3)
  have e64 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e63 x1 x3 x2 x0) : (d1 (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) x1 x3) = x0)
  have e169 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e62 x0 x1 x3 x0).symm) : (op x0 (op x1 x2)) = (op (op (d1 (op (op x0 (op x1 x3)) (op x1 x1)) x1 x0) x1) (op x1 x2))).trans ((e60 (op x0 (op x1 x3)) x1 x0 x2) : (op (op (d1 (op (op x0 (op x1 x3)) (op x1 x1)) x1 x0) x1) (op x1 x2)) = (op x0 (op x1 x3))))
  have e199 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d2 x1 x2) x3)) = (op x0 x1) := fun x0 x1 x2 x3 => (((e169 x0 (d2 x1 x2) (op x2 x2) x3).symm : (op x0 (op (d2 x1 x2) x3)) = (op x0 (op (d2 x1 x2) (op x2 x2)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e58 x1 x2)) : (op x0 (op (d2 x1 x2) (op x2 x2))) = (op x0 x1)))
  have e201 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1)) (e169 x0 x1 x1 x2).symm) : (d2 (op x0 (op x1 x2)) x1) = (d2 (op x0 (op x1 x1)) x1)).trans ((e59 x0 x1) : (d2 (op x0 (op x1 x1)) x1) = x0))
  have e246 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e201 (op (d1 x0 x1 x0) x1) x1 x0).symm : (op (d1 x0 x1 x0) x1) = (d2 (op (op (d1 x0 x1 x0) x1) (op x1 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e57 x0 x1)) : (d2 (op (op (d1 x0 x1 x0) x1) (op x1 x0)) x1) = (d2 (d2 x0 x1) x1)))
  have e278 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op (d2 x0 x1) x2) x3 x4) = (d1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((((e9 x3 (op (d2 x0 x1) x2) x4).symm : (d1 (op (d2 x0 x1) x2) x3 x4) = (op (op (op x3 (op (d2 x0 x1) x2)) x4) (op (d2 x0 x1) x2))).trans ((e199 (op (op x3 (op (d2 x0 x1) x2)) x4) x0 x1 x2) : (op (op (op x3 (op (d2 x0 x1) x2)) x4) (op (d2 x0 x1) x2)) = (op (op (op x3 (op (d2 x0 x1) x2)) x4) x0))).trans ((congrArg (fun (h : M) => (op (op h x4) x0)) (e199 x3 x0 x1 x2)) : (op (op (op x3 (op (d2 x0 x1) x2)) x4) x0) = (op (op (op x3 x0) x4) x0))).trans ((e9 x3 x0 x4) : (op (op (op x3 x0) x4) x0) = (d1 x0 x3 x4)))
  have e387 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e54 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (d1 x0 x1 x3) x1) (op x1 x0)) (op x1 x1)) x1 x2)).trans ((e64 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (op (d1 x0 x1 x3) x1) (op x1 x0)) (op x1 x1)) x1 x2) = (d1 x0 x1 x3)))
  have e406 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e387 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e407 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e387 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e477 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e387 x0 x1 x0 x2).symm) : (op (d1 x0 x1 x2) x1) = (op (d1 x0 x1 x0) x1)).trans ((e246 x0 x1) : (op (d1 x0 x1 x0) x1) = (d2 (d2 x0 x1) x1)))
  have e478 : ∀ (x0 x1 x2 : M), (d2 (d2 (i1 x0 x1 x2) x1) x1) = (op x0 x1) := fun x0 x1 x2 => (((e246 (i1 x0 x1 x2) x1).symm : (d2 (d2 (i1 x0 x1 x2) x1) x1) = (op (d1 (i1 x0 x1 x2) x1 (i1 x0 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e407 x0 x1 x2 (i1 x0 x1 x2))) : (op (d1 (i1 x0 x1 x2) x1 (i1 x0 x1 x2)) x1) = (op x0 x1)))
  have e495 : ∀ (x0 x1 : M), (d1 x0 (op x0 x1) x1) = (d2 (d2 x1 x0) x0) := fun x0 x1 => (((e14 x1 x0 x0).symm : (d1 x0 (op x0 x1) x1) = (op (d1 x1 x0 x0) x0)).trans ((e477 x1 x0 x0) : (op (d1 x1 x0 x0) x0) = (d2 (d2 x1 x0) x0)))
  have e539 : ∀ (x0 x1 x2 : M), (d1 x0 (op x0 x1) x2) = (d2 (d2 x1 x0) x0) := fun x0 x1 x2 => (((e387 x0 (op x0 x1) x1 x2).symm : (d1 x0 (op x0 x1) x2) = (d1 x0 (op x0 x1) x1)).trans ((e495 x0 x1) : (d1 x0 (op x0 x1) x1) = (d2 (d2 x1 x0) x0)))
  have e842 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e406 (op (d2 x0 x1) x2) x0 x0 x0).symm : (op (d2 x0 x1) x2) = (i1 (d1 (op (d2 x0 x1) x2) x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e278 x0 x1 x2 x0 x0)) : (i1 (d1 (op (d2 x0 x1) x2) x0 x0) x0 x0) = (i1 (d1 x0 x0 x0) x0 x0))).trans ((e406 x0 x0 x0 x0) : (i1 (d1 x0 x0 x0) x0 x0) = x0))
  have e845 : ∀ (x1 x2 x3 : M), (d2 (op x3 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(d2 h x1), (e842 h x1 x2)⟩) (d2 (op x3 x2) x1) x3 (e842 (op x3 x2) x1 x2)
  have e846 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => ((e845 x2 x1 x0) : (d2 (op x0 x1) x2) = x0)
  have e853 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (op x0 (op x2 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x1)) (e201 x0 x2 x3).symm) : (op x0 x1) = (op (d2 (op x0 (op x2 x3)) x2) x1)).trans ((e842 (op x0 (op x2 x3)) x2 x1) : (op (d2 (op x0 (op x2 x3)) x2) x1) = (op x0 (op x2 x3))))
  have e944 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 (d2 x2 x1) x1) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d2 h x1)) (e846 x0 x0 x1).symm) : (d2 x0 x1) = (d2 (d2 (op x0 x0) x1) x1)).trans ((e539 x1 (op x0 x0) x0).symm : (d2 (d2 (op x0 x0) x1) x1) = (d1 x1 (op x1 (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 x1 h x0)) (e853 x1 x2 x0 x0).symm) : (d1 x1 (op x1 (op x0 x0)) x0) = (d1 x1 (op x1 x2) x0))).trans ((e539 x1 x2 x0) : (d1 x1 (op x1 x2) x0) = (d2 (d2 x2 x1) x1)))
  have e1018 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => ((((e944 x0 x1 (d2 (i1 x2 x1 x0) x1)) : (d2 x0 x1) = (d2 (d2 (d2 (i1 x2 x1 x0) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e478 x2 x1 x0)) : (d2 (d2 (d2 (i1 x2 x1 x0) x1) x1) x1) = (d2 (op x2 x1) x1))).trans ((e846 x2 x1 x1) : (d2 (op x2 x1) x1) = x2))
  intro ua ub
  exact (e1018 ua ua ua).symm.trans (e1018 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) (op x1 x3)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

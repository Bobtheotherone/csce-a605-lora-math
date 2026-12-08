import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) (op (op x1 x3) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) (op (op x1 x3) x1)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) x1) (op (op x0 x3) x0)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op (op x0 x1) x2) x1) (op (op x0 x3) x0)) x0) x0) = x1)
    have s2_4 : (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901) := (hyp : (op (op (op c910 c900) c911) c900) = (op (op (op c910 c901) c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911 c900).symm : c900 = (op (op (op (op (op (op c910 c900) c911) c900) (op (op c910 c900) c910)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op h (op (op c910 c900) c910)) c910) c910)) s2_4) : (op (op (op (op (op (op c910 c900) c911) c900) (op (op c910 c900) c910)) c910) c910) = (op (op (op (op (op (op c910 c901) c911) c901) (op (op c910 c900) c910)) c910) c910))).trans ((s2_3 c910 c901 c911 c900) : (op (op (op (op (op (op c910 c901) c911) c901) (op (op c910 c900) c910)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (i1 x3 x1 x2)) x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x0) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x0) x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x0) x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x0) x2) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x0) x2) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) x1) (op (op x0 x3) x0)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op (op x0 x1) x2) x1) (op (op x0 x3) x0)) x0) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x2) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op (op x0 x1) x2) x1) x0 x2) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op x0 (i1 x3 x0 x2)) x2) (i1 x3 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op (op x0 h) x2) h), (e6 x0 h x2)⟩) (op (op (op x0 (i1 x3 x0 x2)) x2) (i1 x3 x0 x2)) x3 (e6 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x0) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x0) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op x0 x1) x2) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x0) x2) x0) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op (op x1 x0) x2) x0) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 (i1 x0 x1 x2)) x2) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op (op x1 (i1 x0 x1 x2)) x2) (i1 x0 x1 x2)) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d1 x2 (op x1 x0) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e9 x1 x0 x2).symm) : (op (d1 x0 x1 x2) x2) = (op (op (op (op x1 x0) x2) x0) x2)).trans ((e9 (op x1 x0) x2 x0) : (op (op (op (op x1 x0) x2) x0) x2) = (d1 x2 (op x1 x0) x0)))
  have e16 : ∀ (x0 x1 x2 : M), (i1 (op (d1 x0 x1 x2) x2) (op x1 x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 x0) x0)) (e14 x0 x1 x2)) : (i1 (op (d1 x0 x1 x2) x2) (op x1 x0) x0) = (i1 (d1 x2 (op x1 x0) x0) (op x1 x0) x0)).trans ((e10 x2 (op x1 x0) x0) : (i1 (d1 x2 (op x1 x0) x0) (op x1 x0) x0) = x2))
  have e22 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (op x2 (i1 x0 x2 x1)) (i1 x0 x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op h x1) (op x2 (i1 x0 x2 x1)) (i1 x0 x2 x1))) (e11 x0 x2 x1).symm) : (i1 (op x0 x1) (op x2 (i1 x0 x2 x1)) (i1 x0 x2 x1)) = (i1 (op (d1 (i1 x0 x2 x1) x2 x1) x1) (op x2 (i1 x0 x2 x1)) (i1 x0 x2 x1))).trans ((e16 (i1 x0 x2 x1) x2 x1) : (i1 (op (d1 (i1 x0 x2 x1) x2 x1) x1) (op x2 (i1 x0 x2 x1)) (i1 x0 x2 x1)) = x1))
  have e54 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h (op (op x1 x3) x1)) x1) x1)) (e9 x1 x0 x2).symm) : (op (op (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1) x1) = (op (op (op (op (op (op x1 x0) x2) x0) (op (op x1 x3) x1)) x1) x1)).trans ((e4 x1 x0 x2 x3) : (op (op (op (op (op (op x1 x0) x2) x0) (op (op x1 x3) x1)) x1) x1) = x0))
  have e55 : ∀ (x1 x2 x3 x4 : M), (op (op (d1 (op x4 x1) x1 x2) (op (op x1 x3) x1)) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (d1 h x1 x2) (op (op x1 x3) x1)) x1), (e54 h x1 x2 x3)⟩) (op (op (d1 (op x4 x1) x1 x2) (op (op x1 x3) x1)) x1) x4 (e54 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e56⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1), fun x0 x1 => rfl⟩
  have e58 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e56 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1) x1)).trans ((e54 x0 x1 x0 x0) : (op (op (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1) x1) = x0))
  have e59 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e56 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 (op x0 x1) x1 (op x0 x1)) (op (op x1 (op x0 x1)) x1)) x1)).trans ((e55 x1 (op x0 x1) (op x0 x1) x0) : (op (op (d1 (op x0 x1) x1 (op x0 x1)) (op (op x1 (op x0 x1)) x1)) x1) = x0))
  have e60 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 (op x0 x1) x1 x2) (op (op x1 x3) x1)) x1) = x0 := fun x0 x1 x2 x3 => ((e55 x1 x2 x3 x0) : (op (op (d1 (op x0 x1) x1 x2) (op (op x1 x3) x1)) x1) = x0)
  have e61 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op (op x4 x1) x1) x1 x2) (op (op x1 x3) x1)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) (op (op x1 x3) x1)), (e54 h x1 x2 x3)⟩) (op (d1 (op (op x4 x1) x1) x1 x2) (op (op x1 x3) x1)) x4 (e54 (op (op x4 x1) x1) x1 x2 x3)
  obtain ⟨d3, e62⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e63 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) (op (op x1 x0) x1)) = (d3 x0 x1) := fun x0 x1 => ((e62 x0 x1).symm : (op (d1 x0 x1 x0) (op (op x1 x0) x1)) = (d3 x0 x1))
  have e64 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e62 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1) x1)).trans ((e54 x0 x1 x0 x0) : (op (op (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1) x1) = x0))
  have e65 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e62 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1)) (op (op x1 (op (op x0 x1) x1)) x1))).trans ((e61 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1)) (op (op x1 (op (op x0 x1) x1)) x1)) = x0))
  have e103 : ∀ (x0 x1 : M), (d1 x0 (d3 x1 x0) x0) = (op x1 x0) := fun x0 x1 => (((e9 (d3 x1 x0) x0 x0).symm : (d1 x0 (d3 x1 x0) x0) = (op (op (op (d3 x1 x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e64 x1 x0)) : (op (op (op (d3 x1 x0) x0) x0) x0) = (op x1 x0)))
  have e111 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e59 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (d2 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e64 x0 x1)) : (d2 (op (op (d3 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e113 : ∀ (x0 x1 : M), (d3 (d1 x0 x1 x0) x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0)) (e9 x1 x0 x0).symm) : (d3 (d1 x0 x1 x0) x0) = (d3 (op (op (op x1 x0) x0) x0) x0)).trans ((e65 (op x1 x0) x0) : (d3 (op (op (op x1 x0) x0) x0) x0) = (op x1 x0)))
  have e122 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e58 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x0 x1) x1) x1) x1)).trans ((e65 (d2 x0 x1) x1) : (d3 (op (op (d2 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e171 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (d3 (d2 x0 x1) x1) := fun x0 x1 => (((e122 (d3 x0 x1) x1).symm : (d2 (d3 x0 x1) x1) = (d3 (op (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e111 x0 x1)) : (d3 (op (d3 x0 x1) x1) x1) = (d3 (d2 x0 x1) x1)))
  have e172 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d3 x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d3 x0 x1) x1)) (e103 x1 x0).symm) : (i1 (op x0 x1) (d3 x0 x1) x1) = (i1 (d1 x1 (d3 x0 x1) x1) (d3 x0 x1) x1)).trans ((e10 x1 (d3 x0 x1) x1) : (i1 (d1 x1 (d3 x0 x1) x1) (d3 x0 x1) x1) = x1))
  have e184 : ∀ (x0 x1 : M), (i1 x0 (d3 (d2 x0 x1) x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d3 (d2 x0 x1) x1) x1)) (e58 x0 x1).symm) : (i1 x0 (d3 (d2 x0 x1) x1) x1) = (i1 (op (d2 x0 x1) x1) (d3 (d2 x0 x1) x1) x1)).trans ((e172 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) (d3 (d2 x0 x1) x1) x1) = x1))
  have e187 : ∀ (x0 x1 : M), (d3 (d2 (d1 x0 x1 x0) x0) x0) = x1 := fun x0 x1 => ((((e171 (d1 x0 x1 x0) x0).symm : (d3 (d2 (d1 x0 x1 x0) x0) x0) = (d2 (d3 (d1 x0 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e113 x0 x1)) : (d2 (d3 (d1 x0 x1 x0) x0) x0) = (d2 (op x1 x0) x0))).trans ((e59 x1 x0) : (d2 (op x1 x0) x0) = x1))
  have e189 : ∀ (x0 x2 : M), (d2 (d1 x0 (d3 x2 x0) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(d2 (d1 x0 h x0) x0), (e187 x0 h)⟩) (d2 (d1 x0 (d3 x2 x0) x0) x0) x2 (e187 x0 (d3 x2 x0))
  obtain ⟨d4, e190⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (d1 x1 x0 x1) x1) := ⟨fun x0 x1 => (d2 (d1 x1 x0 x1) x1), fun x0 x1 => rfl⟩
  have e191 : ∀ (x0 x1 : M), (d2 (d1 x0 x1 x0) x0) = (d4 x1 x0) := fun x0 x1 => ((e190 x1 x0).symm : (d2 (d1 x0 x1 x0) x0) = (d4 x1 x0))
  have e192 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e190 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d2 (d1 x1 x0 x1) x1) x1)).trans ((e187 x1 x0) : (d3 (d2 (d1 x1 x0 x1) x1) x1) = x0))
  have e193 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e190 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (d2 (d1 x1 (d3 x0 x1) x1) x1)).trans ((e189 x1 x0) : (d2 (d1 x1 (d3 x0 x1) x1) x1) = x0))
  have e196 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e111 (d4 x0 x1) x1).symm : (d2 (d4 x0 x1) x1) = (op (d3 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e192 x0 x1)) : (op (d3 (d4 x0 x1) x1) x1) = (op x0 x1)))
  have e197 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = (d1 x1 x0 x1) := fun x0 x1 => (((e103 x1 (d4 x0 x1)).symm : (op (d4 x0 x1) x1) = (d1 x1 (d3 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 x1 h x1)) (e192 x0 x1)) : (d1 x1 (d3 (d4 x0 x1) x1) x1) = (d1 x1 x0 x1)))
  have e201 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e122 x0 x1).symm) : (d4 (d2 x0 x1) x1) = (d4 (d3 (op x0 x1) x1) x1)).trans ((e193 (op x0 x1) x1) : (d4 (d3 (op x0 x1) x1) x1) = (op x0 x1)))
  have e203 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e196 x0 x1).symm) : (op (op x0 x1) x1) = (op (d2 (d4 x0 x1) x1) x1)).trans ((e58 (d4 x0 x1) x1) : (op (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e204 : ∀ (x0 x1 : M), (i1 (d4 x0 x1) (d2 x0 x1) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 (d4 x0 x1) h x1)) (e122 x0 x1).symm) : (i1 (d4 x0 x1) (d2 x0 x1) x1) = (i1 (d4 x0 x1) (d3 (op x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 (d4 x0 x1) (d3 h x1) x1)) (e196 x0 x1).symm) : (i1 (d4 x0 x1) (d3 (op x0 x1) x1) x1) = (i1 (d4 x0 x1) (d3 (d2 (d4 x0 x1) x1) x1) x1))).trans ((e184 (d4 x0 x1) x1) : (i1 (d4 x0 x1) (d3 (d2 (d4 x0 x1) x1) x1) x1) = x1))
  have e228 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0) x0) = (d4 x1 x0) := fun x0 x1 => ((((e197 (d2 x1 x0) x0).symm : (d1 x0 (d2 x1 x0) x0) = (op (d4 (d2 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e201 x1 x0)) : (op (d4 (d2 x1 x0) x0) x0) = (op (op x1 x0) x0))).trans ((e203 x1 x0) : (op (op x1 x0) x0) = (d4 x1 x0)))
  have e238 : ∀ (x1 x2 x3 x4 : M), (op (op (op (d1 x4 x1 x2) (op (op x1 x3) x1)) x1) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (d1 h x1 x2) (op (op x1 x3) x1)) x1)) (fun (h : M) => ⟨(op h x1), (e60 h x1 x2 x3)⟩) (op (op (op (d1 x4 x1 x2) (op (op x1 x3) x1)) x1) x1) x4 (e60 (op (op (d1 x4 x1 x2) (op (op x1 x3) x1)) x1) x1 x2 x3)
  have e239 : ∀ (x0 x1 x2 x3 : M), (d4 (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1) = x0 := fun x0 x1 x2 x3 => (((e203 (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1).symm : (d4 (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1) = (op (op (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1) x1)).trans ((e238 x1 x2 x3 x0) : (op (op (op (d1 x0 x1 x2) (op (op x1 x3) x1)) x1) x1) = x0))
  have e273 : ∀ (x1 x2 x3 x4 : M), (op (d1 (d4 x4 x1) x1 x2) (op (op x1 x3) x1)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d4 h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) (op (op x1 x3) x1)), (e239 h x1 x2 x3)⟩) (op (d1 (d4 x4 x1) x1 x2) (op (op x1 x3) x1)) x4 (e239 (d4 x4 x1) x1 x2 x3)
  obtain ⟨d5, e274⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d1 x0 x1 x0) (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e275 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e63 x0 x1).symm : (d3 x0 x1) = (op (d1 x0 x1 x0) (op (op x1 x0) x1))).trans ((e274 x0 x1).symm : (op (d1 x0 x1 x0) (op (op x1 x0) x1)) = (d5 x0 x1)))
  have e276 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e274 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1)).trans ((e239 x0 x1 x0 x0) : (d4 (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1) = x0))
  have e277 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e274 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op (d1 (d4 x0 x1) x1 (d4 x0 x1)) (op (op x1 (d4 x0 x1)) x1))).trans ((e273 x1 (d4 x0 x1) (d4 x0 x1) x0) : (op (d1 (d4 x0 x1) x1 (d4 x0 x1)) (op (op x1 (d4 x0 x1)) x1)) = x0))
  have e279 : ∀ (x1 x2 x3 x4 : M), (d1 (d4 (op x4 (op (op x1 x3) x1)) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d4 (op h (op (op x1 x3) x1)) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e239 h x1 x2 x3)⟩) (d1 (d4 (op x4 (op (op x1 x3) x1)) x1) x1 x2) x4 (e239 (d4 (op x4 (op (op x1 x3) x1)) x1) x1 x2 x3)
  have e280 : ∀ (x0 x1 x2 x3 : M), (d1 (d4 (op x0 (op (op x1 x2) x1)) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e279 x1 x3 x2 x0) : (d1 (d4 (op x0 (op (op x1 x2) x1)) x1) x1 x3) = x0)
  have e302 : ∀ (x0 x1 : M), (i1 x0 (d2 (d5 x0 x1) x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (d5 x0 x1) x1) x1)) (e276 x0 x1).symm) : (i1 x0 (d2 (d5 x0 x1) x1) x1) = (i1 (d4 (d5 x0 x1) x1) (d2 (d5 x0 x1) x1) x1)).trans ((e204 (d5 x0 x1) x1) : (i1 (d4 (d5 x0 x1) x1) (d2 (d5 x0 x1) x1) x1) = x1))
  have e381 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((((e280 (d1 x0 x1 x0) x1 x0 x2).symm : (d1 x0 x1 x0) = (d1 (d4 (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x1 x2)) (e63 x0 x1)) : (d1 (d4 (op (d1 x0 x1 x0) (op (op x1 x0) x1)) x1) x1 x2) = (d1 (d4 (d3 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x1 x2)) (e275 x0 x1)) : (d1 (d4 (d3 x0 x1) x1) x1 x2) = (d1 (d4 (d5 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e276 x0 x1)) : (d1 (d4 (d5 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e399 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e381 x0 x1 x2)) : (i1 (d1 x0 x1 x0) x1 x2) = (i1 (d1 x0 x1 x2) x1 x2)).trans ((e10 x0 x1 x2) : (i1 (d1 x0 x1 x2) x1 x2) = x0))
  have e412 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (d4 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e381 x0 x1 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (d1 x0 x1 x0) x0)).trans ((e191 x0 x1) : (d2 (d1 x0 x1 x0) x0) = (d4 x1 x0)))
  have e413 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x0) x2) = (d4 x1 x0) := fun x0 x1 x2 => (((e381 x0 (d2 x1 x0) x2).symm : (d1 x0 (d2 x1 x0) x2) = (d1 x0 (d2 x1 x0) x0)).trans ((e228 x0 x1) : (d1 x0 (d2 x1 x0) x0) = (d4 x1 x0)))
  have e427 : ∀ (x1 x2 x3 : M), (d1 (i1 x3 x1 x2) x1 (i1 x3 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(d1 h x1 h), (e399 h x1 x2)⟩) (d1 (i1 x3 x1 x2) x1 (i1 x3 x1 x2)) x3 (e399 (i1 x3 x1 x2) x1 x2)
  have e428 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 (i1 x0 x1 x2)) = x0 := fun x0 x1 x2 => ((e427 x1 x2 x0) : (d1 (i1 x0 x1 x2) x1 (i1 x0 x1 x2)) = x0)
  have e436 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (i1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e428 x0 x1 x3).symm) : (i1 x0 x1 x2) = (i1 (d1 (i1 x0 x1 x3) x1 (i1 x0 x1 x3)) x1 x2)).trans ((e399 (i1 x0 x1 x3) x1 x2) : (i1 (d1 (i1 x0 x1 x3) x1 (i1 x0 x1 x3)) x1 x2) = (i1 x0 x1 x3)))
  have e453 : ∀ (x0 x1 x2 : M), (i1 x0 (d2 (d5 x0 x1) x1) x2) = x1 := fun x0 x1 x2 => (((e436 x0 (d2 (d5 x0 x1) x1) x1 x2).symm : (i1 x0 (d2 (d5 x0 x1) x1) x2) = (i1 x0 (d2 (d5 x0 x1) x1) x1)).trans ((e302 x0 x1) : (i1 x0 (d2 (d5 x0 x1) x1) x1) = x1))
  have e459 : ∀ (x0 x1 x2 : M), (d4 (op x0 x1) x2) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((((e412 x2 (op x0 x1) x1).symm : (d4 (op x0 x1) x2) = (d2 (d1 x2 (op x0 x1) x1) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e14 x1 x0 x2).symm) : (d2 (d1 x2 (op x0 x1) x1) x2) = (d2 (op (d1 x1 x0 x2) x2) x2))).trans ((e59 (d1 x1 x0 x2) x2) : (d2 (op (d1 x1 x0 x2) x2) x2) = (d1 x1 x0 x2)))
  have e488 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (d5 x0 x2) x2) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (i1 (op x0 x1) (d5 x0 x2) h)) (e453 x0 x2 x1).symm) : (i1 (op x0 x1) (d5 x0 x2) x2) = (i1 (op x0 x1) (d5 x0 x2) (i1 x0 (d2 (d5 x0 x2) x2) x1))).trans ((congrArg (fun (h : M) => (i1 (op x0 x1) h (i1 x0 (d2 (d5 x0 x2) x2) x1))) (e58 (d5 x0 x2) x2).symm) : (i1 (op x0 x1) (d5 x0 x2) (i1 x0 (d2 (d5 x0 x2) x2) x1)) = (i1 (op x0 x1) (op (d2 (d5 x0 x2) x2) x2) (i1 x0 (d2 (d5 x0 x2) x2) x1)))).trans ((congrArg (fun (h : M) => (i1 (op x0 x1) (op (d2 (d5 x0 x2) x2) h) (i1 x0 (d2 (d5 x0 x2) x2) x1))) (e453 x0 x2 x1).symm) : (i1 (op x0 x1) (op (d2 (d5 x0 x2) x2) x2) (i1 x0 (d2 (d5 x0 x2) x2) x1)) = (i1 (op x0 x1) (op (d2 (d5 x0 x2) x2) (i1 x0 (d2 (d5 x0 x2) x2) x1)) (i1 x0 (d2 (d5 x0 x2) x2) x1)))).trans ((e22 x0 x1 (d2 (d5 x0 x2) x2)) : (i1 (op x0 x1) (op (d2 (d5 x0 x2) x2) (i1 x0 (d2 (d5 x0 x2) x2) x1)) (i1 x0 (d2 (d5 x0 x2) x2) x1)) = x1))
  have e509 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = (d4 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d4 h x1)) (e58 x0 x2).symm) : (d4 x0 x1) = (d4 (op (d2 x0 x2) x2) x1)).trans ((e459 (d2 x0 x2) x2 x1) : (d4 (op (d2 x0 x2) x2) x1) = (d1 x2 (d2 x0 x2) x1))).trans ((e413 x2 x0 x1) : (d1 x2 (d2 x0 x2) x1) = (d4 x0 x2)))
  have e521 : ∀ (x0 x1 x2 : M), (d5 (d4 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x2)) (e509 x0 x2 x1).symm) : (d5 (d4 x0 x1) x2) = (d5 (d4 x0 x2) x2)).trans ((e277 x0 x2) : (d5 (d4 x0 x2) x2) = x0))
  have e532 : ∀ (x0 x1 x2 : M), (d5 (op x0 x1) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x2)) (e201 x0 x1).symm) : (d5 (op x0 x1) x2) = (d5 (d4 (d2 x0 x1) x1) x2)).trans ((e521 (d2 x0 x1) x1 x2) : (d5 (d4 (d2 x0 x1) x1) x2) = (d2 x0 x1)))
  have e589 : ∀ (x0 x2 x3 : M), (op x0 (i1 x3 (d5 x0 x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h (d5 x0 x2) x2)) (fun (h : M) => ⟨(op x0 h), (e488 x0 h x2)⟩) (op x0 (i1 x3 (d5 x0 x2) x2)) x3 (e488 x0 (i1 x3 (d5 x0 x2) x2) x2)
  have e590 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (d5 x0 x2) x2)) = x1 := fun x0 x1 x2 => ((e589 x0 x2 x1) : (op x0 (i1 x1 (d5 x0 x2) x2)) = x1)
  have e603 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x1 x2 x1) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op h x1)) (e590 (op x2 x1) x0 x0).symm) : (op x0 x1) = (op (op (op x2 x1) (i1 x0 (d5 (op x2 x1) x0) x0)) x1)).trans ((e9 x2 x1 (i1 x0 (d5 (op x2 x1) x0) x0)) : (op (op (op x2 x1) (i1 x0 (d5 (op x2 x1) x0) x0)) x1) = (d1 x1 x2 (i1 x0 (d5 (op x2 x1) x0) x0)))).trans ((congrArg (fun (h : M) => (d1 x1 x2 (i1 x0 h x0))) (e532 x2 x1 x0)) : (d1 x1 x2 (i1 x0 (d5 (op x2 x1) x0) x0)) = (d1 x1 x2 (i1 x0 (d2 x2 x1) x0)))).trans ((e381 x1 x2 (i1 x0 (d2 x2 x1) x0)).symm : (d1 x1 x2 (i1 x0 (d2 x2 x1) x0)) = (d1 x1 x2 x1)))
  have e648 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = x2 := fun x0 x1 x2 => (((e603 (d2 x2 x0) x0 x1).symm : (d1 x0 x1 x0) = (op (d2 x2 x0) x0)).trans ((e58 x2 x0) : (op (d2 x2 x0) x0) = x2))
  intro ua ub
  exact (e648 ua ua ua).symm.trans (e648 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) (op (op x1 x3) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

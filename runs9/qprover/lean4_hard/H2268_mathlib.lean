import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x1 x3) x1)) x1) (op x2 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x1 x3) x1)) x1) (op x2 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0) (op x1 x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0) (op x1 x0)) = x2)
    have s2_4 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op (op (op (op c910 c911) c900) (op (op c910 c900) c910)) c910) (op c911 c910))).trans ((congrArg (fun (h : M) => (op (op (op h (op (op c910 c900) c910)) c910) (op c911 c910))) s2_4) : (op (op (op (op (op c910 c911) c900) (op (op c910 c900) c910)) c910) (op c911 c910)) = (op (op (op (op (op c910 c911) c901) (op (op c910 c900) c910)) c910) (op c911 c910)))).trans ((s2_3 c910 c911 c901 c900) : (op (op (op (op (op c910 c911) c901) (op (op c910 c900) c910)) c910) (op c911 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 x2) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 x2) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0) (op x1 x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0) (op x1 x0)) = x2)
  have e5 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op x0 x1) (i1 x2 x0 x1)) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 x1) x2) x0 x1) = x2)
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i1 x1 (op x2 x3) (i1 x0 x2 x3)))) (e5 x2 x3 x0).symm) : (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3)))).trans ((e5 (op x2 x3) (i1 x0 x2 x3) x1) : (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1))
  have e11 : ∀ (x0 x2 x3 x4 : M), (i1 (op x0 x4) (op x2 x3) (i1 x0 x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i1 h (op x2 x3) (i1 x0 x2 x3)), (e8 x0 h x2 x3)⟩) (i1 (op x0 x4) (op x2 x3) (i1 x0 x2 x3)) x4 (e8 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i1 x0 (op x0 x0) (i1 x1 x0 x0)) := ⟨fun x0 x1 => (i1 x0 (op x0 x0) (i1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e12 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (i1 x1 (op x1 x1) (i1 x0 x1 x1)))).trans ((e8 x0 x1 x1 x1) : (op x0 (i1 x1 (op x1 x1) (i1 x0 x1 x1))) = x1))
  have e15 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e12 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (i1 (op x0 x1) (op (op x0 x1) (op x0 x1)) (i1 x0 (op x0 x1) (op x0 x1)))).trans ((e11 x0 (op x0 x1) (op x0 x1) x1) : (i1 (op x0 x1) (op (op x0 x1) (op x0 x1)) (i1 x0 (op x0 x1) (op x0 x1))) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (i1 x0 x1 x2) := fun x0 x1 x2 => (((e6 x1 x2 (d1 x0 (op x1 x2))).symm : (d1 x0 (op x1 x2)) = (i1 (op (op x1 x2) (d1 x0 (op x1 x2))) x1 x2)).trans ((congrArg (fun (h : M) => (i1 h x1 x2)) (e14 (op x1 x2) x0)) : (i1 (op (op x1 x2) (d1 x0 (op x1 x2))) x1 x2) = (i1 x0 x1 x2)))
  have e41 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op x0 x1) (op x4 (op x1 x0))) (op (op x0 x3) x0)) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x0))) (fun (h : M) => ⟨(op (op (op (op x0 x1) h) (op (op x0 x3) x0)) x0), (e4 x0 x1 h x3)⟩) (op (op (op (op x0 x1) (op x4 (op x1 x0))) (op (op x0 x3) x0)) x0) x4 (e4 x0 x1 (op x4 (op x1 x0)) x3)
  obtain ⟨d2, e42⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op (op (op x1 x2) x0) (op (op x1 x0) x1)) x1) := ⟨fun x0 x1 x2 => (op (op (op (op x1 x2) x0) (op (op x1 x0) x1)) x1), fun x0 x1 x2 => rfl⟩
  have e44 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1 x2) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x1))) (e42 x0 x1 x2)) : (op (d2 x0 x1 x2) (op x2 x1)) = (op (op (op (op (op x1 x2) x0) (op (op x1 x0) x1)) x1) (op x2 x1))).trans ((e4 x1 x2 x0 x0) : (op (op (op (op (op x1 x2) x0) (op (op x1 x0) x1)) x1) (op x2 x1)) = x0))
  have e46 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) (op x2 (op x1 x0))) (op (op x0 x3) x0)) x0) = x2 := fun x0 x1 x2 x3 => ((e41 x0 x1 x3 x2) : (op (op (op (op x0 x1) (op x2 (op x1 x0))) (op (op x0 x3) x0)) x0) = x2)
  have e47 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) (op (op x4 x0) (op x1 x0))) (op (op x0 x3) x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) (op x1 x0))) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op (op x0 x3) x0)), (e4 x0 x1 h x3)⟩) (op (op (op x0 x1) (op (op x4 x0) (op x1 x0))) (op (op x0 x3) x0)) x4 (e4 x0 x1 (op (op x4 x0) (op x1 x0)) x3)
  obtain ⟨d3, e48⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op (op x1 x2) x0) (op (op x1 x0) x1)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) (op (op x1 x0) x1)), fun x0 x1 x2 => rfl⟩
  have e49 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op (op x0 x2) x0)) = (d3 x2 x0 x1) := fun x0 x1 x2 => ((e48 x2 x0 x1).symm : (op (op (op x0 x1) x2) (op (op x0 x2) x0)) = (d3 x2 x0 x1))
  have e50 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1 x2) x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op x2 x1))) (e48 x0 x1 x2)) : (op (op (d3 x0 x1 x2) x1) (op x2 x1)) = (op (op (op (op (op x1 x2) x0) (op (op x1 x0) x1)) x1) (op x2 x1))).trans ((e4 x1 x2 x0 x0) : (op (op (op (op (op x1 x2) x0) (op (op x1 x0) x1)) x1) (op x2 x1)) = x0))
  have e51 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) (op x2 x1)) x1 x2) = x0 := fun x0 x1 x2 => (((e48 (op (op x0 x1) (op x2 x1)) x1 x2) : (d3 (op (op x0 x1) (op x2 x1)) x1 x2) = (op (op (op x1 x2) (op (op x0 x1) (op x2 x1))) (op (op x1 (op (op x0 x1) (op x2 x1))) x1))).trans ((e47 x1 x2 (op (op x0 x1) (op x2 x1)) x0) : (op (op (op x1 x2) (op (op x0 x1) (op x2 x1))) (op (op x1 (op (op x0 x1) (op x2 x1))) x1)) = x0))
  have e87 : ∀ (x1 x2 x3 : M), (op (d3 (op x3 (op x2 x1)) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x2 x1))) (fun (h : M) => ⟨(op (d3 h x1 x2) x1), (e50 h x1 x2)⟩) (op (d3 (op x3 (op x2 x1)) x1 x2) x1) x3 (e50 (op x3 (op x2 x1)) x1 x2)
  have e88 : ∀ (x0 x1 x2 : M), (op (d3 (op x0 (op x1 x2)) x2 x1) x2) = x0 := fun x0 x1 x2 => ((e87 x2 x1 x0) : (op (d3 (op x0 (op x1 x2)) x2 x1) x2) = x0)
  have e107 : ∀ (x1 x2 x3 : M), (op (op (d3 x3 x1 x2) x1) (op x2 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op x2 x1)), (e51 h x1 x2)⟩) (op (op (d3 x3 x1 x2) x1) (op x2 x1)) x3 (e51 (d3 x3 x1 x2) x1 x2)
  obtain ⟨d4, e108⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (op (op x0 x1) (op x2 x1)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x2 x1)), fun x0 x1 x2 => rfl⟩
  have e109 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d4 x0 x1 x2) := fun x0 x1 x2 => ((e108 x0 x1 x2).symm : (op (op x0 x1) (op x2 x1)) = (d4 x0 x1 x2))
  have e111 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e108 (d3 x0 x1 x2) x1 x2) : (d4 (d3 x0 x1 x2) x1 x2) = (op (op (d3 x0 x1 x2) x1) (op x2 x1))).trans ((e107 x1 x2 x0) : (op (op (d3 x0 x1 x2) x1) (op x2 x1)) = x0))
  have e128 : ∀ (x0 x1 x2 : M), (i1 (d4 x0 x1 x2) x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x0 x1)) (e109 x0 x1 x2).symm) : (i1 (d4 x0 x1 x2) x0 x1) = (i1 (op (op x0 x1) (op x2 x1)) x0 x1)).trans ((e6 x0 x1 (op x2 x1)) : (i1 (op (op x0 x1) (op x2 x1)) x0 x1) = (op x2 x1)))
  have e145 : ∀ (x0 x1 x2 : M), (d1 x0 (d3 (op x0 (op x1 x2)) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d3 (op x0 (op x1 x2)) x2 x1))) (e88 x0 x1 x2).symm) : (d1 x0 (d3 (op x0 (op x1 x2)) x2 x1)) = (d1 (op (d3 (op x0 (op x1 x2)) x2 x1) x2) (d3 (op x0 (op x1 x2)) x2 x1))).trans ((e15 (d3 (op x0 (op x1 x2)) x2 x1) x2) : (d1 (op (d3 (op x0 (op x1 x2)) x2 x1) x2) (d3 (op x0 (op x1 x2)) x2 x1)) = x2))
  have e170 : ∀ (x0 x1 : M), (d4 (op x0 x1) x0 (op x0 x0)) = (d3 x0 x0 x1) := fun x0 x1 => (((e109 (op x0 x1) x0 (op x0 x0)).symm : (d4 (op x0 x1) x0 (op x0 x0)) = (op (op (op x0 x1) x0) (op (op x0 x0) x0))).trans ((e49 x0 x1 x0) : (op (op (op x0 x1) x0) (op (op x0 x0) x0)) = (d3 x0 x0 x1)))
  have e227 : ∀ (x0 x1 x3 : M), (d3 (op x0 (op x1 (d1 x0 x3))) (d1 x0 x3) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op x0 (op x1 h)) h x1), (e145 x0 x1 h)⟩) (d3 (op x0 (op x1 (d1 x0 x3))) (d1 x0 x3) x1) x3 (e145 x0 x1 (d1 x0 x3))
  obtain ⟨d5, e228⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x1 (op x0 x0)) x0 x0) := ⟨fun x0 x1 => (d3 (op x1 (op x0 x0)) x0 x0), fun x0 x1 => rfl⟩
  have e230 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e228 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x0 (op x1 x1)) x1 x1))).trans ((e145 x0 x1 x1) : (d1 x0 (d3 (op x0 (op x1 x1)) x1 x1)) = x1))
  have e231 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e228 (d1 x0 x1) x0) : (d5 (d1 x0 x1) x0) = (d3 (op x0 (op (d1 x0 x1) (d1 x0 x1))) (d1 x0 x1) (d1 x0 x1))).trans ((e227 x0 (d1 x0 x1) x1) : (d3 (op x0 (op (d1 x0 x1) (d1 x0 x1))) (d1 x0 x1) (d1 x0 x1)) = x1))
  have e243 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e230 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e14 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  have e251 : ∀ (x0 x1 x2 : M), (d5 (i1 x0 x1 x2) x0) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x0)) (e22 x0 x1 x2).symm) : (d5 (i1 x0 x1 x2) x0) = (d5 (d1 x0 (op x1 x2)) x0)).trans ((e231 x0 (op x1 x2)) : (d5 (d1 x0 (op x1 x2)) x0) = (op x1 x2)))
  have e271 : ∀ (x0 x1 x2 : M), (d1 x0 (d3 (op x0 x1) x2 (d5 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (d3 (op x0 h) x2 (d5 x2 x1)))) (e243 x2 x1).symm) : (d1 x0 (d3 (op x0 x1) x2 (d5 x2 x1))) = (d1 x0 (d3 (op x0 (op (d5 x2 x1) x2)) x2 (d5 x2 x1)))).trans ((e145 x0 (d5 x2 x1) x2) : (d1 x0 (d3 (op x0 (op (d5 x2 x1) x2)) x2 (d5 x2 x1))) = x2))
  have e331 : ∀ (x0 x1 x3 : M), (d3 (op x0 x1) (d1 x0 x3) (d5 (d1 x0 x3) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op x0 x1) h (d5 h x1)), (e271 x0 x1 h)⟩) (d3 (op x0 x1) (d1 x0 x3) (d5 (d1 x0 x3) x1)) x3 (e271 x0 x1 (d1 x0 x3))
  have e332 : ∀ (x0 x1 x2 : M), (d3 (op x0 x1) (d1 x0 x2) (d5 (d1 x0 x2) x1)) = x2 := fun x0 x1 x2 => ((e331 x0 x1 x2) : (d3 (op x0 x1) (d1 x0 x2) (d5 (d1 x0 x2) x1)) = x2)
  have e348 : ∀ (x0 x1 : M), (d3 (op x0 x0) (d1 x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 x0) (d1 x0 x1) h)) (e231 x0 x1).symm) : (d3 (op x0 x0) (d1 x0 x1) x1) = (d3 (op x0 x0) (d1 x0 x1) (d5 (d1 x0 x1) x0))).trans ((e332 x0 x0 x1) : (d3 (op x0 x0) (d1 x0 x1) (d5 (d1 x0 x1) x0)) = x1))
  have e353 : ∀ (x0 x1 : M), (op x0 x0) = (d4 x1 (d1 x0 x1) x1) := fun x0 x1 => (((e111 (op x0 x0) (d1 x0 x1) x1).symm : (op x0 x0) = (d4 (d3 (op x0 x0) (d1 x0 x1) x1) (d1 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d4 h (d1 x0 x1) x1)) (e348 x0 x1)) : (d4 (d3 (op x0 x0) (d1 x0 x1) x1) (d1 x0 x1) x1) = (d4 x1 (d1 x0 x1) x1)))
  have e362 : ∀ (x0 x1 x2 : M), (i1 (op (d4 x0 (d1 x1 x0) x0) x2) x1 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op h x2) x1 x1)) (e353 x1 x0).symm) : (i1 (op (d4 x0 (d1 x1 x0) x0) x2) x1 x1) = (i1 (op (op x1 x1) x2) x1 x1)).trans ((e6 x1 x1 x2) : (i1 (op (op x1 x1) x2) x1 x1) = x2))
  have e544 : ∀ (x0 x1 : M), (d3 x0 x0 (d1 x1 x0)) = (d4 x1 x0 (op x0 x0)) := fun x0 x1 => (((e170 x0 (d1 x1 x0)).symm : (d3 x0 x0 (d1 x1 x0)) = (d4 (op x0 (d1 x1 x0)) x0 (op x0 x0))).trans ((congrArg (fun (h : M) => (d4 h x0 (op x0 x0))) (e14 x0 x1)) : (d4 (op x0 (d1 x1 x0)) x0 (op x0 x0)) = (d4 x1 x0 (op x0 x0))))
  have e615 : ∀ (x0 x1 x3 : M), (op (d4 x0 (d1 x1 x0) x0) (i1 x3 x1 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x1 x1)) (fun (h : M) => ⟨(op (d4 x0 (d1 x1 x0) x0) h), (e362 x0 x1 h)⟩) (op (d4 x0 (d1 x1 x0) x0) (i1 x3 x1 x1)) x3 (e362 x0 x1 (i1 x3 x1 x1))
  obtain ⟨d6, e616⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (d4 x0 (d1 x1 x0) x0) x0) := ⟨fun x0 x1 => (op (d4 x0 (d1 x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e618 : ∀ (x0 x1 : M), (i1 (d6 x0 x1) x1 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1 x1)) (e616 x0 x1)) : (i1 (d6 x0 x1) x1 x1) = (i1 (op (d4 x0 (d1 x1 x0) x0) x0) x1 x1)).trans ((e362 x0 x1 x0) : (i1 (op (d4 x0 (d1 x1 x0) x0) x0) x1 x1) = x0))
  have e619 : ∀ (x0 x1 : M), (d6 (i1 x0 x1 x1) x1) = x0 := fun x0 x1 => (((e616 (i1 x0 x1 x1) x1) : (d6 (i1 x0 x1 x1) x1) = (op (d4 (i1 x0 x1 x1) (d1 x1 (i1 x0 x1 x1)) (i1 x0 x1 x1)) (i1 x0 x1 x1))).trans ((e615 (i1 x0 x1 x1) x1 x0) : (op (d4 (i1 x0 x1 x1) (d1 x1 (i1 x0 x1 x1)) (i1 x0 x1 x1)) (i1 x0 x1 x1)) = x0))
  have e630 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d6 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e618 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (i1 (d6 x1 x0) x0 x0))).trans ((e5 x0 x0 (d6 x1 x0)) : (op (op x0 x0) (i1 (d6 x1 x0) x0 x0)) = (d6 x1 x0)))
  have e632 : ∀ (x0 x1 : M), (op x0 x0) = (d5 x1 (d6 x1 x0)) := fun x0 x1 => (((e251 (d6 x1 x0) x0 x0).symm : (op x0 x0) = (d5 (i1 (d6 x1 x0) x0 x0) (d6 x1 x0))).trans ((congrArg (fun (h : M) => (d5 h (d6 x1 x0))) (e618 x1 x0)) : (d5 (i1 (d6 x1 x0) x0 x0) (d6 x1 x0)) = (d5 x1 (d6 x1 x0))))
  have e636 : ∀ (x0 x1 : M), (d6 (op x0 x1) x1) = (d4 x1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e128 x1 x1 x0).symm) : (d6 (op x0 x1) x1) = (d6 (i1 (d4 x1 x1 x0) x1 x1) x1)).trans ((e619 (d4 x1 x1 x0) x1) : (d6 (i1 (d4 x1 x1 x0) x1 x1) x1) = (d4 x1 x1 x0)))
  have e718 : ∀ (x0 x1 x2 : M), (op (d5 x0 (d6 x0 x1)) x2) = (d6 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e632 x1 x0).symm) : (op (d5 x0 (d6 x0 x1)) x2) = (op (op x1 x1) x2)).trans ((e630 x1 x2) : (op (op x1 x1) x2) = (d6 x2 x1)))
  have e738 : ∀ (x0 x1 : M), (d4 x0 x0 (op x1 x1)) = (d6 (d6 x0 x1) x0) := fun x0 x1 => (((e636 (op x1 x1) x0).symm : (d4 x0 x0 (op x1 x1)) = (d6 (op (op x1 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e630 x1 x0)) : (d6 (op (op x1 x1) x0) x0) = (d6 (d6 x0 x1) x0)))
  have e742 : ∀ (x0 x1 x2 : M), (d6 (d1 x0 (d5 x1 (d6 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((e718 x1 x2 (d1 x0 (d5 x1 (d6 x1 x2)))).symm : (d6 (d1 x0 (d5 x1 (d6 x1 x2))) x2) = (op (d5 x1 (d6 x1 x2)) (d1 x0 (d5 x1 (d6 x1 x2))))).trans ((e14 (d5 x1 (d6 x1 x2)) x0) : (op (d5 x1 (d6 x1 x2)) (d1 x0 (d5 x1 (d6 x1 x2)))) = x0))
  have e767 : ∀ (x1 x2 x3 : M), (d1 (d6 x3 x2) (d5 x1 (d6 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d6 h x2)) (fun (h : M) => ⟨(d1 h (d5 x1 (d6 x1 x2))), (e742 h x1 x2)⟩) (d1 (d6 x3 x2) (d5 x1 (d6 x1 x2))) x3 (e742 (d6 x3 x2) x1 x2)
  obtain ⟨d7, e768⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d1 x0 (d5 x0 (d6 x0 x1))) := ⟨fun x0 x1 => (d1 x0 (d5 x0 (d6 x0 x1))), fun x0 x1 => rfl⟩
  have e770 : ∀ (x0 x1 : M), (d6 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e768 x0 x1)) : (d6 (d7 x0 x1) x1) = (d6 (d1 x0 (d5 x0 (d6 x0 x1))) x1)).trans ((e742 x0 x0 x1) : (d6 (d1 x0 (d5 x0 (d6 x0 x1))) x1) = x0))
  have e771 : ∀ (x0 x1 : M), (d7 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((e768 (d6 x0 x1) x1) : (d7 (d6 x0 x1) x1) = (d1 (d6 x0 x1) (d5 (d6 x0 x1) (d6 (d6 x0 x1) x1)))).trans ((e767 (d6 x0 x1) x1 x0) : (d1 (d6 x0 x1) (d5 (d6 x0 x1) (d6 (d6 x0 x1) x1))) = x0))
  have e774 : ∀ (x0 x1 : M), (i1 x0 x1 x1) = (d7 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1 x1)) (e770 x0 x1).symm) : (i1 x0 x1 x1) = (i1 (d6 (d7 x0 x1) x1) x1 x1)).trans ((e618 (d7 x0 x1) x1) : (i1 (d6 (d7 x0 x1) x1) x1 x1) = (d7 x0 x1)))
  have e2492 : ∀ (x0 x1 : M), (d4 (d4 x0 x1 (op x1 x1)) x1 (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1 (d1 x0 x1))) (e544 x1 x0).symm) : (d4 (d4 x0 x1 (op x1 x1)) x1 (d1 x0 x1)) = (d4 (d3 x1 x1 (d1 x0 x1)) x1 (d1 x0 x1))).trans ((e111 x1 x1 (d1 x0 x1)) : (d4 (d3 x1 x1 (d1 x0 x1)) x1 (d1 x0 x1)) = x1))
  have e4459 : ∀ (x0 : M), (d4 (d6 (d6 x0 x0) x0) x0 (d1 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h x0 (d1 x0 x0))) (e738 x0 x0).symm) : (d4 (d6 (d6 x0 x0) x0) x0 (d1 x0 x0)) = (d4 (d4 x0 x0 (op x0 x0)) x0 (d1 x0 x0))).trans ((e2492 x0 x0) : (d4 (d4 x0 x0 (op x0 x0)) x0 (d1 x0 x0)) = x0))
  have e18190 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op (op x0 x1) x4) (op (op x0 x3) x0)) x0) (op x1 x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) h) (op (op x0 x3) x0)) x0)) (fun (h : M) => ⟨(op h (op x1 x0)), (e46 x0 x1 h x3)⟩) (op (op (op (op (op x0 x1) x4) (op (op x0 x3) x0)) x0) (op x1 x0)) x4 (e46 x0 x1 (op (op (op (op x0 x1) x4) (op (op x0 x3) x0)) x0) x3)
  have e18191 : ∀ (x0 x1 x2 x3 : M), (d4 (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0 x1) = x2 := fun x0 x1 x2 x3 => (((e109 (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0 x1).symm : (d4 (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0 x1) = (op (op (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0) (op x1 x0))).trans ((e18190 x0 x1 x3 x2) : (op (op (op (op (op x0 x1) x2) (op (op x0 x3) x0)) x0) (op x1 x0)) = x2))
  have e18392 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) (d4 x4 x0 x1)) (op (op x0 x3) x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (d4 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op (op x0 x3) x0)), (e18191 x0 x1 h x3)⟩) (op (op (op x0 x1) (d4 x4 x0 x1)) (op (op x0 x3) x0)) x4 (e18191 x0 x1 (d4 x4 x0 x1) x3)
  have e18393 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (d4 x2 x0 x1)) (op (op x0 x3) x0)) = x2 := fun x0 x1 x2 x3 => ((e18392 x0 x1 x3 x2) : (op (op (op x0 x1) (d4 x2 x0 x1)) (op (op x0 x3) x0)) = x2)
  have e18637 : ∀ (x0 x1 : M), (d4 x0 x0 (op x0 x1)) = (d6 (d6 x0 x0) x0) := fun x0 x1 => ((((((e636 (op x0 x1) x0).symm : (d4 x0 x0 (op x0 x1)) = (d6 (op (op x0 x1) x0) x0)).trans ((e630 x0 (op (op x0 x1) x0)).symm : (d6 (op (op x0 x1) x0) x0) = (op (op x0 x0) (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op (op h x0) (op (op x0 x1) x0))) (e14 x0 x0).symm) : (op (op x0 x0) (op (op x0 x1) x0)) = (op (op (op x0 (d1 x0 x0)) x0) (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op (op (op x0 (d1 x0 x0)) h) (op (op x0 x1) x0))) (e4459 x0).symm) : (op (op (op x0 (d1 x0 x0)) x0) (op (op x0 x1) x0)) = (op (op (op x0 (d1 x0 x0)) (d4 (d6 (d6 x0 x0) x0) x0 (d1 x0 x0))) (op (op x0 x1) x0)))).trans ((e18393 x0 (d1 x0 x0) (d6 (d6 x0 x0) x0) x1) : (op (op (op x0 (d1 x0 x0)) (d4 (d6 (d6 x0 x0) x0) x0 (d1 x0 x0))) (op (op x0 x1) x0)) = (d6 (d6 x0 x0) x0)))
  have e18952 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d6 x0 x0) := fun x0 x1 => (((((e128 x0 x0 (op x0 x1)).symm : (op (op x0 x1) x0) = (i1 (d4 x0 x0 (op x0 x1)) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e18637 x0 x1)) : (i1 (d4 x0 x0 (op x0 x1)) x0 x0) = (i1 (d6 (d6 x0 x0) x0) x0 x0))).trans ((e774 (d6 (d6 x0 x0) x0) x0) : (i1 (d6 (d6 x0 x0) x0) x0 x0) = (d7 (d6 (d6 x0 x0) x0) x0))).trans ((e771 (d6 x0 x0) x0) : (d7 (d6 (d6 x0 x0) x0) x0) = (d6 x0 x0)))
  have e18999 : ∀ (x0 x1 : M), (op x0 x1) = (d6 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e14 x1 x0).symm) : (op x0 x1) = (op (op x1 (d1 x0 x1)) x1)).trans ((e18952 x1 (d1 x0 x1)) : (op (op x1 (d1 x0 x1)) x1) = (d6 x1 x1)))
  have e19109 : ∀ (x0 x1 x2 : M), (d6 (op x0 x1) (op x0 x1)) = x2 := fun x0 x1 x2 => (((e18999 (d2 x2 x1 x0) (op x0 x1)).symm : (d6 (op x0 x1) (op x0 x1)) = (op (d2 x2 x1 x0) (op x0 x1))).trans ((e44 x2 x1 x0) : (op (d2 x2 x1 x0) (op x0 x1)) = x2))
  intro ua ub
  exact (e19109 ua ua ua).symm.trans (e19109 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x1 x3) x1)) x1) (op x2 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

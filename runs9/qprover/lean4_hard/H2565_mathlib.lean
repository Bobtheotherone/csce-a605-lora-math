import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x1))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x1))) x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 (op c900 c910))) = (op c901 (op c911 (op c901 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) x0))) = x1)
    have s2_4 : (op c900 (op c911 (op c900 c910))) = (op c901 (op c911 (op c901 c910))) := (hyp : (op c900 (op c911 (op c900 c910))) = (op c901 (op c911 (op c901 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op (op c900 (op c911 (op c900 c910))) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h c910)))) s2_4) : (op c910 (op c910 (op (op c900 (op c911 (op c900 c910))) c910))) = (op c910 (op c910 (op (op c901 (op c911 (op c901 c910))) c910))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op (op c901 (op c911 (op c901 c910))) c910))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op x2 (op (i1 x3 x1 x2) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 (op x0 x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 (op x0 x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x2 (op x0 x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op x2 (op x0 x1))) x1 x2) x0 (e2 x1 x2 (op x0 (op x2 (op x0 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) x0))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 (op x0 x2))) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op x1 (op x0 x2))) x2 x1) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2 x1) (op x1 (op (i1 x3 x2 x1) x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x1)) (fun (h : M) => ⟨(op h (op x1 (op h x2))), (e6 h x1 x2)⟩) (op (i1 x3 x2 x1) (op x1 (op (i1 x3 x2 x1) x2))) x3 (e6 (i1 x3 x2 x1) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op x1 (op x0 x2))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op x0 x2))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 x2))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op x1 (op x0 x2))) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op x0 (op x1 (op x0 x2))) x2 x1)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op x1 (op x0 x2))) x2 x1) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (i1 x0 x1 x2) (op x2 (op (i1 x0 x1 x2) x1)))).trans ((e7 x2 x1 x0) : (op (i1 x0 x1 x2) (op x2 (op (i1 x0 x1 x2) x1))) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d1 x0 x1 (op x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e9 x1 x0 x2).symm) : (op x0 (d1 x1 x0 x2)) = (op x0 (op x1 (op x0 (op x1 x2))))).trans ((e9 x0 x1 (op x1 x2)) : (op x0 (op x1 (op x0 (op x1 x2)))) = (d1 x0 x1 (op x1 x2))))
  have e16 : ∀ (x0 x1 x2 : M), (i1 (op x0 (d1 x1 x0 x2)) (op x1 x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 x2) x1)) (e14 x0 x1 x2)) : (i1 (op x0 (d1 x1 x0 x2)) (op x1 x2) x1) = (i1 (d1 x0 x1 (op x1 x2)) (op x1 x2) x1)).trans ((e10 x0 x1 (op x1 x2)) : (i1 (d1 x0 x1 (op x1 x2)) (op x1 x2) x1) = x0))
  have e26 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e9 x1 x2 x0).symm) : (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) x0))) = x1))
  have e27 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2 x0) x0)), (e26 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x2 x0) x0)) x3 (e26 x0 (op x0 x3) x2)
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0 x1) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0 x1) x1)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e28 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e26 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e31 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e28 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0))).trans ((e27 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0)) = x1))
  obtain ⟨d3, e34⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e35 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => ((e34 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d3 x0 x1))
  have e36 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e34 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e26 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e39 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 x0))) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x2 x0), (e26 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 x0))) x2 x0) x3 (e26 x0 (op x0 (op x0 (op x3 x0))) x2)
  have e40 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1 := fun x0 x1 x2 => ((e39 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1)
  have e58 : ∀ (x0 x1 : M), (d1 x0 x0 (d3 x1 x0)) = (op x0 x1) := fun x0 x1 => (((e9 x0 x0 (d3 x1 x0)).symm : (d1 x0 x0 (d3 x1 x0)) = (op x0 (op x0 (op x0 (d3 x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e36 x0 x1)) : (op x0 (op x0 (op x0 (d3 x1 x0)))) = (op x0 x1)))
  have e62 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e31 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e36 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e117 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e26 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op x2 (op (d1 x0 x3 x2) x2))) x1 x2)).trans ((e40 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op x2 (op (d1 x0 x3 x2) x2))) x1 x2) = (d1 x0 x3 x2)))
  have e121 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e40 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (op x1 (op x1 (op (d1 x0 x0 x1) x1))) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op x1 (op x1 h)) x2 x1)) (e35 x0 x1)) : (d1 (op x1 (op x1 (op (d1 x0 x0 x1) x1))) x2 x1) = (d1 (op x1 (op x1 (d3 x0 x1))) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e36 x1 x0)) : (d1 (op x1 (op x1 (d3 x0 x1))) x2 x1) = (d1 x0 x2 x1)))
  have e129 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e62 x1 x0).symm) : (d2 (d2 x0 x1) x1) = (d2 (op x1 (d3 x0 x1)) x1)).trans ((e31 x1 (d3 x0 x1)) : (d2 (op x1 (d3 x0 x1)) x1) = (d3 x0 x1)))
  have e142 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e117 x0 x3 x2 x1).symm) : (i1 (d1 x0 x1 x2) x2 x3) = (i1 (d1 x0 x3 x2) x2 x3)).trans ((e10 x0 x3 x2) : (i1 (d1 x0 x3 x2) x2 x3) = x0))
  have e143 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x3 x1) = x0 := fun x0 x1 x2 x3 => (((e117 (i1 x0 x1 x2) x2 x1 x3).symm : (d1 (i1 x0 x1 x2) x3 x1) = (d1 (i1 x0 x1 x2) x2 x1)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x2 x1) = x0))
  have e189 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d3 x2 x0)) = (op x0 x2) := fun x0 x1 x2 => (((e117 x0 x0 (d3 x2 x0) x1).symm : (d1 x0 x1 (d3 x2 x0)) = (d1 x0 x0 (d3 x2 x0))).trans ((e58 x0 x2) : (d1 x0 x0 (d3 x2 x0)) = (op x0 x2)))
  have e190 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (d3 x1 x0) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d3 x1 x0) x2)) (e58 x0 x1).symm) : (i1 (op x0 x1) (d3 x1 x0) x2) = (i1 (d1 x0 x0 (d3 x1 x0)) (d3 x1 x0) x2)).trans ((e142 x0 x0 (d3 x1 x0) x2) : (i1 (d1 x0 x0 (d3 x1 x0)) (d3 x1 x0) x2) = x0))
  have e227 : ∀ (x0 x1 x2 : M), (i1 x0 (d3 (d2 x0 x1) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d3 (d2 x0 x1) x1) x2)) (e30 x1 x0).symm) : (i1 x0 (d3 (d2 x0 x1) x1) x2) = (i1 (op x1 (d2 x0 x1)) (d3 (d2 x0 x1) x1) x2)).trans ((e190 x1 (d2 x0 x1) x2) : (i1 (op x1 (d2 x0 x1)) (d3 (d2 x0 x1) x1) x2) = x1))
  have e243 : ∀ (x0 x2 x3 : M), (d3 (d2 x0 (i1 x0 x3 x2)) (i1 x0 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h x2)) (fun (h : M) => ⟨(d3 (d2 x0 h) h), (e227 x0 h x2)⟩) (d3 (d2 x0 (i1 x0 x3 x2)) (i1 x0 x3 x2)) x3 (e227 x0 (i1 x0 x3 x2) x2)
  have e244 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 (i1 x0 x1 x2)) (i1 x0 x1 x2)) = x1 := fun x0 x1 x2 => ((e243 x0 x2 x1) : (d3 (d2 x0 (i1 x0 x1 x2)) (i1 x0 x1 x2)) = x1)
  have e246 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) x1) = (op x0 x2) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d3 (d1 x0 x1 x2) h)) (e16 x1 x0 x2).symm) : (d3 (d1 x0 x1 x2) x1) = (d3 (d1 x0 x1 x2) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0))).trans ((congrArg (fun (h : M) => (d3 h (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0))) (e31 x1 (d1 x0 x1 x2)).symm) : (d3 (d1 x0 x1 x2) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0)) = (d3 (d2 (op x1 (d1 x0 x1 x2)) x1) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0)))).trans ((congrArg (fun (h : M) => (d3 (d2 (op x1 (d1 x0 x1 x2)) h) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0))) (e16 x1 x0 x2).symm) : (d3 (d2 (op x1 (d1 x0 x1 x2)) x1) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0)) = (d3 (d2 (op x1 (d1 x0 x1 x2)) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0)) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0)))).trans ((e244 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0) : (d3 (d2 (op x1 (d1 x0 x1 x2)) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0)) (i1 (op x1 (d1 x0 x1 x2)) (op x0 x2) x0)) = (op x0 x2)))
  have e265 : ∀ (x0 x1 x2 x3 : M), (d3 x0 x1) = (op (i1 x0 x2 x3) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d3 h x1)) (e143 x0 x2 x3 x1).symm) : (d3 x0 x1) = (d3 (d1 (i1 x0 x2 x3) x1 x2) x1)).trans ((e246 (i1 x0 x2 x3) x1 x2) : (d3 (d1 (i1 x0 x2 x3) x1 x2) x1) = (op (i1 x0 x2 x3) x2)))
  have e270 : ∀ (x0 x1 x2 : M), (d3 (op x0 x1) x2) = (d2 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d3 h x2)) (e189 x0 x2 x1).symm) : (d3 (op x0 x1) x2) = (d3 (d1 x0 x2 (d3 x1 x0)) x2)).trans ((e246 x0 x2 (d3 x1 x0)) : (d3 (d1 x0 x2 (d3 x1 x0)) x2) = (op x0 (d3 x1 x0)))).trans ((e62 x0 x1) : (op x0 (d3 x1 x0)) = (d2 x1 x0)))
  have e283 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d3 h x1)) (e30 x2 x0).symm) : (d3 x0 x1) = (d3 (op x2 (d2 x0 x2)) x1)).trans ((e270 x2 (d2 x0 x2) x1) : (d3 (op x2 (d2 x0 x2)) x1) = (d2 (d2 x0 x2) x2))).trans ((e129 x0 x2) : (d2 (d2 x0 x2) x2) = (d3 x0 x2)))
  have e292 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e283 x1 x0 x2).symm) : (op x0 (d3 x1 x2)) = (op x0 (d3 x1 x0))).trans ((e62 x0 x1) : (op x0 (d3 x1 x0)) = (d2 x1 x0)))
  have e409 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d1 x1 x1 x2) := fun x0 x1 x2 => (((((e292 x1 x0 x0).symm : (d2 x0 x1) = (op x1 (d3 x0 x0))).trans ((congrArg (fun (h : M) => (op x1 h)) (e265 x0 x0 (op x1 x2) x0)) : (op x1 (d3 x0 x0)) = (op x1 (op (i1 x0 (op x1 x2) x0) (op x1 x2))))).trans ((e9 x1 (i1 x0 (op x1 x2) x0) x2) : (op x1 (op (i1 x0 (op x1 x2) x0) (op x1 x2))) = (d1 x1 (i1 x0 (op x1 x2) x0) x2))).trans ((e121 x1 x2 (i1 x0 (op x1 x2) x0)).symm : (d1 x1 (i1 x0 (op x1 x2) x0) x2) = (d1 x1 x1 x2)))
  have e433 : ∀ (x0 x1 x2 : M), (d1 x0 x0 (op x0 x1)) = x2 := fun x0 x1 x2 => ((((e14 x0 x0 x1).symm : (d1 x0 x0 (op x0 x1)) = (op x0 (d1 x0 x0 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e409 x2 x0 x1).symm) : (op x0 (d1 x0 x0 x1)) = (op x0 (d2 x2 x0)))).trans ((e30 x0 x2) : (op x0 (d2 x2 x0)) = x2))
  intro ua ub
  exact (e433 ua ua ua).symm.trans (e433 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x1))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

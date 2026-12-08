import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x2 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x2 x2) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op (op x2 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 x0) (op (op (op x2 x2) x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op (op c900 c910) (op (op (op c900 c900) c910) c910)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h (op (op (op c900 c900) c910) c910)))) s2_4) : (op (op c910 c910) (op (op c900 c910) (op (op (op c900 c900) c910) c910))) = (op (op c910 c910) (op (op c901 c910) (op (op (op c900 c900) c910) c910))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op (op c901 c910) (op (op (op c900 c900) c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op (op x2 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 x0) (op (op (op x2 x2) x0) x0))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) x3) x0) (op (op (op x2 x2) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op h x0) (op (op (op x2 x2) x0) x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 x0) x3) x0) (op (op (op x2 x2) x0) x0)) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op (op x0 x0) x1) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op (op x0 x0) x1) x1)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x0) x0)))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op (op x1 x0) (op (op (op x1 x1) x0) x0))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op x0 x0) x1) x0) (op (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0) x0))).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op (op (op (op x0 x0) x1) x0) (op (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0) x0)) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) x0) (op (op (op x2 x2) x0) x0)) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op (op x0 x0) x1) x0) (op (op (op x2 x2) x0) x0)) = x1)
  have e20 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e40 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 x1))) (e20 x1 x0).symm) : (op (i1 x0 (d1 x0 x1)) (d1 x2 x1)) = (op (op x1 x1) (d1 x2 x1))).trans ((e12 x1 x2) : (op (op x1 x1) (d1 x2 x1)) = x2))
  have e42 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e20 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e13 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  have e51 : ∀ (x0 x1 x3 : M), (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (i1 x0 (d1 x0 x1)) h), (e42 x0 x1 h)⟩) (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) x3 (e42 x0 x1 (d1 x3 x1))
  obtain ⟨d2, e52⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e53 : ∀ (x0 x1 : M), (op (i1 x0 (d1 x0 x1)) x0) = (d2 x0 x1) := fun x0 x1 => ((e52 x0 x1).symm : (op (i1 x0 (d1 x0 x1)) x0) = (d2 x0 x1))
  have e54 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e52 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (i1 x0 (d1 x0 x1)) x0) x1)).trans ((e42 x0 x1 x0) : (d1 (op (i1 x0 (d1 x0 x1)) x0) x1) = x0))
  have e55 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e52 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1))).trans ((e51 (d1 x0 x1) x1 x0) : (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1)) = x0))
  have e59 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e54 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d2 x1 x0) x0))).trans ((e12 x0 (d2 x1 x0)) : (op (op x0 x0) (d1 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e63 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (d1 x0 x1)) h)) (e54 x2 x1).symm) : (op (i1 x0 (d1 x0 x1)) x2) = (op (i1 x0 (d1 x0 x1)) (d1 (d2 x2 x1) x1))).trans ((e40 x0 x1 (d2 x2 x1)) : (op (i1 x0 (d1 x0 x1)) (d1 (d2 x2 x1) x1)) = (d2 x2 x1)))
  have e66 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x0) = (i1 x0 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e53 x0 x1).symm) : (i1 (d2 x0 x1) x0) = (i1 (op (i1 x0 (d1 x0 x1)) x0) x0)).trans ((e6 (i1 x0 (d1 x0 x1)) x0) : (i1 (op (i1 x0 (d1 x0 x1)) x0) x0) = (i1 x0 (d1 x0 x1))))
  have e87 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x1) (op (d2 x1 x2) x1)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d2 x0 x1) x1) (op h x1))) (e59 x2 x1).symm) : (op (op (d2 x0 x1) x1) (op (d2 x1 x2) x1)) = (op (op (d2 x0 x1) x1) (op (op (op x2 x2) x1) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (op (op (op x2 x2) x1) x1))) (e59 x1 x0).symm) : (op (op (d2 x0 x1) x1) (op (op (op x2 x2) x1) x1)) = (op (op (op (op x1 x1) x0) x1) (op (op (op x2 x2) x1) x1)))).trans ((e14 x1 x0 x2) : (op (op (op (op x1 x1) x0) x1) (op (op (op x2 x2) x1) x1)) = x0))
  have e88 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 (op (d2 x1 x2) x1)) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op (d2 x1 x2) x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e87 h x1 x2)⟩) (op (d2 (op x3 (op (d2 x1 x2) x1)) x1) x1) x3 (e87 (op x3 (op (d2 x1 x2) x1)) x1 x2)
  have e89 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 (op (d2 x1 x2) x1)) x1) x1) = x0 := fun x0 x1 x2 => ((e88 x1 x2 x0) : (op (d2 (op x0 (op (d2 x1 x2) x1)) x1) x1) = x0)
  have e93 : ∀ (x0 x1 : M), (i1 x0 (d1 x0 (op (d2 x1 x1) x1))) = x1 := fun x0 x1 => (((e20 (op (d2 x1 x1) x1) x0).symm : (i1 x0 (d1 x0 (op (d2 x1 x1) x1))) = (op (op (d2 x1 x1) x1) (op (d2 x1 x1) x1))).trans ((e87 x1 x1 x1) : (op (op (d2 x1 x1) x1) (op (d2 x1 x1) x1)) = x1))
  have e97 : ∀ (x1 x2 x3 : M), (op (op (d2 x3 x1) x1) (op (d2 x1 x2) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (d2 h x1) x1)) (fun (h : M) => ⟨(op h (op (d2 x1 x2) x1)), (e89 h x1 x2)⟩) (op (op (d2 x3 x1) x1) (op (d2 x1 x2) x1)) x3 (e89 (op (d2 x3 x1) x1) x1 x2)
  obtain ⟨d3, e98⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (d2 x1 x0) x1)) := ⟨fun x0 x1 => (op x0 (op (d2 x1 x0) x1)), fun x0 x1 => rfl⟩
  have e99 : ∀ (x0 x1 : M), (op x0 (op (d2 x1 x0) x1)) = (d3 x0 x1) := fun x0 x1 => ((e98 x0 x1).symm : (op x0 (op (d2 x1 x0) x1)) = (d3 x0 x1))
  have e101 : ∀ (x0 x1 : M), (d3 (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((e98 (op (d2 x0 x1) x1) x1) : (d3 (op (d2 x0 x1) x1) x1) = (op (op (d2 x0 x1) x1) (op (d2 x1 (op (d2 x0 x1) x1)) x1))).trans ((e97 x1 (op (d2 x0 x1) x1) x0) : (op (op (d2 x0 x1) x1) (op (d2 x1 (op (d2 x0 x1) x1)) x1)) = x0))
  have e116 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e55 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (d2 (d1 x0 x1) x1) x1) x1)).trans ((e101 (d1 x0 x1) x1) : (d3 (op (d2 (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e162 : ∀ (x0 x2 : M), (d1 x0 (op (d2 (i1 x0 x2) (i1 x0 x2)) (i1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d1 x0 (op (d2 h h) h)), (e93 x0 h)⟩) (d1 x0 (op (d2 (i1 x0 x2) (i1 x0 x2)) (i1 x0 x2))) x2 (e93 x0 (i1 x0 x2))
  obtain ⟨d4, e163⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x1 (op (d2 x0 x0) x0)) := ⟨fun x0 x1 => (d1 x1 (op (d2 x0 x0) x0)), fun x0 x1 => rfl⟩
  have e166 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e163 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (d1 x0 (op (d2 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)))).trans ((e162 x0 x1) : (d1 x0 (op (d2 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))) = x1))
  have e168 : ∀ (x0 x2 : M), (op (d2 (i1 x0 (d1 x0 x2)) (i1 x0 (d1 x0 x2))) (i1 x0 (d1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 (d1 x0 h))) (fun (h : M) => ⟨(op (d2 h h) h), (e93 x0 h)⟩) (op (d2 (i1 x0 (d1 x0 x2)) (i1 x0 (d1 x0 x2))) (i1 x0 (d1 x0 x2))) x2 (e93 x0 (i1 x0 (d1 x0 x2)))
  obtain ⟨d5, e169⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (d2 x0 x0) x0) := ⟨fun x0 => (op (d2 x0 x0) x0), fun x0 => rfl⟩
  have e170 : ∀ (x0 : M), (op (d2 x0 x0) x0) = (d5 x0) := fun x0 => ((e169 x0).symm : (op (d2 x0 x0) x0) = (d5 x0))
  have e171 : ∀ (x0 x1 : M), (i1 x0 (d1 x0 (d5 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 (d1 x0 h))) (e169 x1)) : (i1 x0 (d1 x0 (d5 x1))) = (i1 x0 (d1 x0 (op (d2 x1 x1) x1)))).trans ((e93 x0 x1) : (i1 x0 (d1 x0 (op (d2 x1 x1) x1))) = x1))
  have e172 : ∀ (x0 x1 : M), (d5 (i1 x0 (d1 x0 x1))) = x1 := fun x0 x1 => (((e169 (i1 x0 (d1 x0 x1))) : (d5 (i1 x0 (d1 x0 x1))) = (op (d2 (i1 x0 (d1 x0 x1)) (i1 x0 (d1 x0 x1))) (i1 x0 (d1 x0 x1)))).trans ((e168 x0 x1) : (op (d2 (i1 x0 (d1 x0 x1)) (i1 x0 (d1 x0 x1))) (i1 x0 (d1 x0 x1))) = x1))
  have e182 : ∀ (x0 x1 : M), (d4 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x0 x1))) (e6 x0 x1).symm) : (d4 x0 (op x0 x1)) = (d4 (i1 (op x0 x1) x1) (op x0 x1))).trans ((e166 (op x0 x1) x1) : (d4 (i1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e187 : ∀ (x0 x2 : M), (d1 x0 (d5 (i1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d1 x0 (d5 h)), (e171 x0 h)⟩) (d1 x0 (d5 (i1 x0 x2))) x2 (e171 x0 (i1 x0 x2))
  have e188 : ∀ (x0 x1 : M), (d1 x0 (d5 (i1 x0 x1))) = x1 := fun x0 x1 => ((e187 x0 x1) : (d1 x0 (d5 (i1 x0 x1))) = x1)
  have e193 : ∀ (x0 x1 : M), (d2 x0 (d5 x1)) = (op x1 x0) := fun x0 x1 => (((e63 x0 (d5 x1) x0).symm : (d2 x0 (d5 x1)) = (op (i1 x0 (d1 x0 (d5 x1))) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e171 x0 x1)) : (op (i1 x0 (d1 x0 (d5 x1))) x0) = (op x1 x0)))
  have e197 : ∀ (x0 x2 : M), (i1 x0 (d1 x0 (d5 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d5 h)) (fun (h : M) => ⟨(i1 x0 (d1 x0 h)), (e172 x0 h)⟩) (i1 x0 (d1 x0 (d5 x2))) x2 (e172 x0 (d5 x2))
  obtain ⟨d6, e198⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (i1 x0 (d1 x0 x0)) := ⟨fun x0 => (i1 x0 (d1 x0 x0)), fun x0 => rfl⟩
  have e199 : ∀ (x0 : M), (op x0 x0) = (d6 x0) := fun x0 => (((e20 x0 x0) : (op x0 x0) = (i1 x0 (d1 x0 x0))).trans ((e198 x0).symm : (i1 x0 (d1 x0 x0)) = (d6 x0)))
  have e200 : ∀ (x0 : M), (d5 (d6 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d5 h)) (e198 x0)) : (d5 (d6 x0)) = (d5 (i1 x0 (d1 x0 x0)))).trans ((e172 x0 x0) : (d5 (i1 x0 (d1 x0 x0))) = x0))
  have e201 : ∀ (x0 : M), (d6 (d5 x0)) = x0 := fun x0 => (((e198 (d5 x0)) : (d6 (d5 x0)) = (i1 (d5 x0) (d1 (d5 x0) (d5 x0)))).trans ((e197 (d5 x0) x0) : (i1 (d5 x0) (d1 (d5 x0) (d5 x0))) = x0))
  have e205 : ∀ (x0 x1 : M), (i1 x0 (d1 x0 x1)) = (d6 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 (d1 x0 h))) (e200 x1).symm) : (i1 x0 (d1 x0 x1)) = (i1 x0 (d1 x0 (d5 (d6 x1))))).trans ((e171 x0 (d6 x1)) : (i1 x0 (d1 x0 (d5 (d6 x1)))) = (d6 x1)))
  have e207 : ∀ (x0 : M), (i1 (d6 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e199 x0).symm) : (i1 (d6 x0) x0) = (i1 (op x0 x0) x0)).trans ((e6 x0 x0) : (i1 (op x0 x0) x0) = x0))
  have e213 : ∀ (x0 : M), (d3 (d6 x0) x0) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e199 x0).symm) : (d3 (d6 x0) x0) = (d3 (op x0 x0) x0)).trans ((e116 x0 x0) : (d3 (op x0 x0) x0) = (d1 x0 x0)))
  have e214 : ∀ (x0 : M), (i1 (d5 x0) x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e170 x0).symm) : (i1 (d5 x0) x0) = (i1 (op (d2 x0 x0) x0) x0)).trans ((e6 (d2 x0 x0) x0) : (i1 (op (d2 x0 x0) x0) x0) = (d2 x0 x0)))
  have e215 : ∀ (x0 x1 : M), (op (d5 x0) (op (d2 x0 x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (d2 x0 x1) x0))) (e170 x0).symm) : (op (d5 x0) (op (d2 x0 x1) x0)) = (op (op (d2 x0 x0) x0) (op (d2 x0 x1) x0))).trans ((e87 x0 x0 x1) : (op (op (d2 x0 x0) x0) (op (d2 x0 x1) x0)) = x0))
  have e222 : ∀ (x0 : M), (d3 (d5 x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d3 h x0)) (e170 x0).symm) : (d3 (d5 x0) x0) = (d3 (op (d2 x0 x0) x0) x0)).trans ((e116 (d2 x0 x0) x0) : (d3 (op (d2 x0 x0) x0) x0) = (d1 (d2 x0 x0) x0))).trans ((e54 x0 x0) : (d1 (d2 x0 x0) x0) = x0))
  have e228 : ∀ (x0 : M), (d4 x0 (d6 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h (d6 x0))) (e207 x0).symm) : (d4 x0 (d6 x0)) = (d4 (i1 (d6 x0) x0) (d6 x0))).trans ((e166 (d6 x0) x0) : (d4 (i1 (d6 x0) x0) (d6 x0)) = x0))
  have e229 : ∀ (x0 : M), (d1 (d6 x0) (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 (d6 x0) (d5 h))) (e207 x0).symm) : (d1 (d6 x0) (d5 x0)) = (d1 (d6 x0) (d5 (i1 (d6 x0) x0)))).trans ((e188 (d6 x0) x0) : (d1 (d6 x0) (d5 (i1 (d6 x0) x0))) = x0))
  have e231 : ∀ (x0 : M), (d3 x0 (d6 x0)) = (d6 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (d6 x0))) (e200 x0).symm) : (d3 x0 (d6 x0)) = (d3 (d5 (d6 x0)) (d6 x0))).trans ((e222 (d6 x0)) : (d3 (d5 (d6 x0)) (d6 x0)) = (d6 x0)))
  have e232 : ∀ (x0 : M), (d4 (d5 x0) x0) = (d5 x0) := fun x0 => (((congrArg (fun (h : M) => (d4 (d5 x0) h)) (e201 x0).symm) : (d4 (d5 x0) x0) = (d4 (d5 x0) (d6 (d5 x0)))).trans ((e228 (d5 x0)) : (d4 (d5 x0) (d6 (d5 x0))) = (d5 x0)))
  have e244 : ∀ (x0 : M), (d2 x0 (d5 x0)) = (d6 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h (d5 x0))) (e229 x0).symm) : (d2 x0 (d5 x0)) = (d2 (d1 (d6 x0) (d5 x0)) (d5 x0))).trans ((e55 (d6 x0) (d5 x0)) : (d2 (d1 (d6 x0) (d5 x0)) (d5 x0)) = (d6 x0)))
  have e251 : ∀ (x0 : M), (op (d5 x0) (op (d6 x0) x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op (d5 x0) (op h x0))) (e244 x0).symm) : (op (d5 x0) (op (d6 x0) x0)) = (op (d5 x0) (op (d2 x0 (d5 x0)) x0))).trans ((e99 (d5 x0) x0) : (op (d5 x0) (op (d2 x0 (d5 x0)) x0)) = (d3 (d5 x0) x0))).trans ((e222 x0) : (d3 (d5 x0) x0) = x0))
  have e265 : ∀ (x0 x1 : M), (op (d6 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((e193 x1 (d6 x0)).symm : (op (d6 x0) x1) = (d2 x1 (d5 (d6 x0)))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e200 x0)) : (d2 x1 (d5 (d6 x0))) = (d2 x1 x0)))
  have e299 : ∀ (x0 : M), (op (d5 x0) (d2 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (d5 x0) h)) (e265 x0 x0).symm) : (op (d5 x0) (d2 x0 x0)) = (op (d5 x0) (op (d6 x0) x0))).trans ((e251 x0) : (op (d5 x0) (op (d6 x0) x0)) = x0))
  have e304 : ∀ (x0 : M), (d2 x0 x0) = (d5 x0) := fun x0 => ((((e182 (d5 x0) (d2 x0 x0)).symm : (d2 x0 x0) = (d4 (d5 x0) (op (d5 x0) (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (d4 (d5 x0) h)) (e299 x0)) : (d4 (d5 x0) (op (d5 x0) (d2 x0 x0))) = (d4 (d5 x0) x0))).trans ((e232 x0) : (d4 (d5 x0) x0) = (d5 x0)))
  have e307 : ∀ (x0 : M), (d5 x0) = (d6 x0) := fun x0 => ((((((e304 x0).symm : (d5 x0) = (d2 x0 x0)).trans ((e214 x0).symm : (d2 x0 x0) = (i1 (d5 x0) x0))).trans ((congrArg (fun (h : M) => (i1 h x0)) (e304 x0).symm) : (i1 (d5 x0) x0) = (i1 (d2 x0 x0) x0))).trans ((e66 x0 x0) : (i1 (d2 x0 x0) x0) = (i1 x0 (d1 x0 x0)))).trans ((e205 x0 x0) : (i1 x0 (d1 x0 x0)) = (d6 x0)))
  have e314 : ∀ (x0 : M), (d6 (d6 x0)) = x0 := fun x0 => (((e307 (d6 x0)).symm : (d6 (d6 x0)) = (d5 (d6 x0))).trans ((e200 x0) : (d5 (d6 x0)) = x0))
  have e318 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((((e213 x0).symm : (d1 x0 x0) = (d3 (d6 x0) x0)).trans ((congrArg (fun (h : M) => (d3 (d6 x0) h)) (e314 x0).symm) : (d3 (d6 x0) x0) = (d3 (d6 x0) (d6 (d6 x0))))).trans ((e231 (d6 x0)) : (d3 (d6 x0) (d6 (d6 x0))) = (d6 (d6 x0)))).trans ((e314 x0) : (d6 (d6 x0)) = x0))
  have e323 : ∀ (x0 : M), (d6 x0) = x0 := fun x0 => (((((e307 x0).symm : (d6 x0) = (d5 x0)).trans ((e304 x0).symm : (d5 x0) = (d2 x0 x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e318 x0).symm) : (d2 x0 x0) = (d2 (d1 x0 x0) x0))).trans ((e55 x0 x0) : (d2 (d1 x0 x0) x0) = x0))
  have e325 : ∀ (x0 : M), (i1 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e323 x0).symm) : (i1 x0 x0) = (i1 (d6 x0) x0)).trans ((e207 x0) : (i1 (d6 x0) x0) = x0))
  have e327 : ∀ (x0 : M), (d4 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h x0)) (e325 x0).symm) : (d4 x0 x0) = (d4 (i1 x0 x0) x0)).trans ((e166 x0 x0) : (d4 (i1 x0 x0) x0) = x0))
  have e328 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1 x0) := fun x0 x1 => ((((e193 x1 x0).symm : (op x0 x1) = (d2 x1 (d5 x0))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e307 x0)) : (d2 x1 (d5 x0)) = (d2 x1 (d6 x0)))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e323 x0)) : (d2 x1 (d6 x0)) = (d2 x1 x0)))
  have e329 : ∀ (x0 x1 : M), (d2 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((e328 (i1 x1 x0) x0).symm : (d2 x0 (i1 x1 x0)) = (op (i1 x1 x0) x0)).trans ((e5 x1 x0) : (op (i1 x1 x0) x0) = x1))
  have e333 : ∀ (x0 x1 : M), (d4 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e328 x0 x1).symm) : (d4 x0 (d2 x1 x0)) = (d4 x0 (op x0 x1))).trans ((e182 x0 x1) : (d4 x0 (op x0 x1)) = x1))
  have e345 : ∀ (x0 x1 : M), (d2 (d2 x0 (d2 x0 x1)) x0) = x0 := fun x0 x1 => ((((((e328 x0 (d2 x0 (d2 x0 x1))).symm : (d2 (d2 x0 (d2 x0 x1)) x0) = (op x0 (d2 x0 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e328 (d2 x0 x1) x0).symm) : (op x0 (d2 x0 (d2 x0 x1))) = (op x0 (op (d2 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op h (op (d2 x0 x1) x0))) (e323 x0).symm) : (op x0 (op (d2 x0 x1) x0)) = (op (d6 x0) (op (d2 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op h (op (d2 x0 x1) x0))) (e307 x0).symm) : (op (d6 x0) (op (d2 x0 x1) x0)) = (op (d5 x0) (op (d2 x0 x1) x0)))).trans ((e215 x0 x1) : (op (d5 x0) (op (d2 x0 x1) x0)) = x0))
  have e348 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d2 x0 h) x0)) (e329 x0 x1).symm) : (d2 (d2 x0 x1) x0) = (d2 (d2 x0 (d2 x0 (i1 x1 x0))) x0)).trans ((e345 x0 (i1 x1 x0)) : (d2 (d2 x0 (d2 x0 (i1 x1 x0))) x0) = x0))
  have e355 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e329 x1 x0).symm) : (d2 x0 x1) = (d2 (d2 x1 (i1 x0 x1)) x1)).trans ((e348 x1 (i1 x0 x1)) : (d2 (d2 x1 (i1 x0 x1)) x1) = x1))
  have e356 : ∀ (x0 x1 : M), (d2 x0 x1) = x0 := fun x0 x1 => ((((e333 x0 (d2 x0 x1)).symm : (d2 x0 x1) = (d4 x0 (d2 (d2 x0 x1) x0))).trans ((congrArg (fun (h : M) => (d4 x0 h)) (e348 x0 x1)) : (d4 x0 (d2 (d2 x0 x1) x0)) = (d4 x0 x0))).trans ((e327 x0) : (d4 x0 x0) = x0))
  have e360 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e355 x1 x0).symm : x0 = (d2 x1 x0)).trans ((e356 x1 x0) : (d2 x1 x0) = x1))
  intro ua ub
  exact (e360 ua ua).symm.trans (e360 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 x1) (op (op (op x2 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

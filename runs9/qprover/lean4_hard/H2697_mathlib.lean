import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op (op x0 x2) x0) (op x0 x2)) x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op (op x0 x2) x0) (op x0 x2)) x2)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c900 c910) c900) (op c900 c910)) = (op (op (op c901 c910) c901) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op (op x1 x2) x1) (op x1 x2)) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op (op x1 x2) x1) (op x1 x2)) x2)) = x1)
    have s2_4 : (op (op (op c900 c910) c900) (op c900 c910)) = (op (op (op c901 c910) c901) (op c901 c910)) := (hyp : (op (op (op c900 c910) c900) (op c900 c910)) = (op (op (op c901 c910) c901) (op c901 c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op c900 c900) (op (op (op (op c900 c910) c900) (op c900 c910)) c910))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op h c910))) s2_4) : (op (op c900 c900) (op (op (op (op c900 c910) c900) (op c900 c910)) c910)) = (op (op c900 c900) (op (op (op (op c901 c910) c901) (op c901 c910)) c910)))).trans ((s2_3 c900 c901 c910) : (op (op c900 c900) (op (op (op (op c901 c910) c901) (op c901 c910)) c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x1) x0) (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op x0 x1) x0) (op x0 x1)) x1) x0 (e2 x1 (op (op (op x0 x1) x0) (op x0 x1)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op (op x1 x2) x1) (op x1 x2)) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op (op x1 x2) x1) (op x1 x2)) x2)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x1) x0) (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op (op x0 x1) x0) (op x0 x1)) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op (op h x1) h) (op h x1)), (e6 h x1)⟩) (op (op (op (i1 x2 x1) x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) (op x0 x1)) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) (op x0 x1)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op (op x0 x1) x0) (op x0 x1)) = (d1 x0 x1))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) (op (i1 x0 x1) x1))).trans ((e7 x1 x0) : (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0))
  have e14 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op (op x0 x1) x0)) = (d1 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x0 x1) x0))) (e9 x0 x1).symm) : (op (d1 x0 x1) (op (op x0 x1) x0)) = (op (op (op (op x0 x1) x0) (op x0 x1)) (op (op x0 x1) x0))).trans ((e9 (op x0 x1) x0) : (op (op (op (op x0 x1) x0) (op x0 x1)) (op (op x0 x1) x0)) = (d1 (op x0 x1) x0)))
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d1 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x2))) (e9 x1 x2).symm) : (op (op x0 x0) (op (d1 x1 x2) x2)) = (op (op x0 x0) (op (op (op (op x1 x2) x1) (op x1 x2)) x2))).trans ((e4 x0 x1 x2) : (op (op x0 x0) (op (op (op (op x1 x2) x1) (op x1 x2)) x2)) = x1))
  obtain ⟨d2, e23⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e24 : ∀ (x0 : M), (op (d1 x0 x0) x0) = (d2 x0) := fun x0 => ((e23 x0).symm : (op (d1 x0 x0) x0) = (d2 x0))
  have e25 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e23 x1)) : (op (op x0 x0) (d2 x1)) = (op (op x0 x0) (op (d1 x1 x1) x1))).trans ((e21 x0 x1 x1) : (op (op x0 x0) (op (d1 x1 x1) x1)) = x1))
  obtain ⟨d3, e41⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e42 : ∀ (x0 : M), (op (op x0 x0) x0) = (d3 x0) := fun x0 => ((e41 x0).symm : (op (op x0 x0) x0) = (d3 x0))
  have e56 : ∀ (x0 x1 : M), (d3 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e42 (op (d1 x0 x1) x1)).symm : (d3 (op (d1 x0 x1) x1)) = (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1))).trans ((e21 (op (d1 x0 x1) x1) x0 x1) : (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1)) = x0))
  obtain ⟨d4, e58⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e59 : ∀ (x0 : M), (d3 x0) = (d4 x0) := fun x0 => (((e42 x0).symm : (d3 x0) = (op (op x0 x0) x0)).trans ((e58 x0).symm : (op (op x0 x0) x0) = (d4 x0)))
  obtain ⟨d5, e74⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e75 : ∀ (x0 : M), (d2 x0) = (d5 x0) := fun x0 => (((e24 x0).symm : (d2 x0) = (op (d1 x0 x0) x0)).trans ((e74 x0).symm : (op (d1 x0 x0) x0) = (d5 x0)))
  have e98 : ∀ (x0 x1 : M), (op (op x0 x0) (d5 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e75 x1).symm) : (op (op x0 x0) (d5 x1)) = (op (op x0 x0) (d2 x1))).trans ((e25 x0 x1) : (op (op x0 x0) (d2 x1)) = x1))
  obtain ⟨d6, e108⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e109 : ∀ (x0 : M), (d4 x0) = (d6 x0) := fun x0 => ((((e59 x0).symm : (d4 x0) = (d3 x0)).trans ((e42 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e108 x0).symm : (op (op x0 x0) x0) = (d6 x0)))
  have e115 : ∀ (x0 x1 : M), (d6 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => ((((e109 (op (d1 x0 x1) x1)).symm : (d6 (op (d1 x0 x1) x1)) = (d4 (op (d1 x0 x1) x1))).trans ((e59 (op (d1 x0 x1) x1)).symm : (d4 (op (d1 x0 x1) x1)) = (d3 (op (d1 x0 x1) x1)))).trans ((e56 x0 x1) : (d3 (op (d1 x0 x1) x1)) = x0))
  obtain ⟨d7, e117⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e118 : ∀ (x0 : M), (d5 x0) = (d7 x0) := fun x0 => ((((e75 x0).symm : (d5 x0) = (d2 x0)).trans ((e24 x0).symm : (d2 x0) = (op (d1 x0 x0) x0))).trans ((e117 x0).symm : (op (d1 x0 x0) x0) = (d7 x0)))
  have e138 : ∀ (x0 x1 : M), (op (op x0 x0) (d7 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e118 x1).symm) : (op (op x0 x0) (d7 x1)) = (op (op x0 x0) (d5 x1))).trans ((e98 x0 x1) : (op (op x0 x0) (d5 x1)) = x1))
  obtain ⟨d8, e148⟩ : ∃ d8 : M → M, ∀ (x0 : M), (d8 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e149 : ∀ (x0 : M), (d6 x0) = (d8 x0) := fun x0 => (((((e109 x0).symm : (d6 x0) = (d4 x0)).trans ((e59 x0).symm : (d4 x0) = (d3 x0))).trans ((e42 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e148 x0).symm : (op (op x0 x0) x0) = (d8 x0)))
  have e155 : ∀ (x0 x1 : M), (d8 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e149 (op (d1 x0 x1) x1)).symm : (d8 (op (d1 x0 x1) x1)) = (d6 (op (d1 x0 x1) x1))).trans ((e115 x0 x1) : (d6 (op (d1 x0 x1) x1)) = x0))
  have e156 : ∀ (x1 x2 : M), (op (d1 (d8 x2) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d8 h)) (fun (h : M) => ⟨(op (d1 h x1) x1), (e155 h x1)⟩) (op (d1 (d8 x2) x1) x1) x2 (e155 (d8 x2) x1)
  obtain ⟨d9, e157⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e158 : ∀ (x0 : M), (d7 x0) = (d9 x0) := fun x0 => (((((e118 x0).symm : (d7 x0) = (d5 x0)).trans ((e75 x0).symm : (d5 x0) = (d2 x0))).trans ((e24 x0).symm : (d2 x0) = (op (d1 x0 x0) x0))).trans ((e157 x0).symm : (op (d1 x0 x0) x0) = (d9 x0)))
  have e160 : ∀ (x0 : M), (d9 (d8 x0)) = x0 := fun x0 => (((e157 (d8 x0)) : (d9 (d8 x0)) = (op (d1 (d8 x0) (d8 x0)) (d8 x0))).trans ((e156 (d8 x0) x0) : (op (d1 (d8 x0) (d8 x0)) (d8 x0)) = x0))
  have e168 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = (d9 x0) := fun x0 x1 => (((e160 (op (d1 x0 x1) x1)).symm : (op (d1 x0 x1) x1) = (d9 (d8 (op (d1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d9 h)) (e155 x0 x1)) : (d9 (d8 (op (d1 x0 x1) x1))) = (d9 x0)))
  have e178 : ∀ (x0 x1 : M), (op (op x0 x0) (d9 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e158 x1).symm) : (op (op x0 x0) (d9 x1)) = (op (op x0 x0) (d7 x1))).trans ((e138 x0 x1) : (op (op x0 x0) (d7 x1)) = x1))
  have e179 : ∀ (x0 x2 : M), (d9 (op (op x0 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(d9 h), (e178 x0 h)⟩) (d9 (op (op x0 x0) x2)) x2 (e178 x0 (op (op x0 x0) x2))
  have e180 : ∀ (x0 x1 : M), (d9 (op (op x0 x0) x1)) = x1 := fun x0 x1 => ((e179 x0 x1) : (d9 (op (op x0 x0) x1)) = x1)
  have e187 : ∀ (x0 x2 : M), (op (op x0 x0) (d9 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d9 h)) (fun (h : M) => ⟨(op (op x0 x0) h), (e180 x0 h)⟩) (op (op x0 x0) (d9 x2)) x2 (e180 x0 (d9 x2))
  obtain ⟨d10, e188⟩ : ∃ d10 : M → M, ∀ (x0 : M), (d10 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e189 : ∀ (x0 : M), (d8 x0) = (d10 x0) := fun x0 => ((((((e149 x0).symm : (d8 x0) = (d6 x0)).trans ((e109 x0).symm : (d6 x0) = (d4 x0))).trans ((e59 x0).symm : (d4 x0) = (d3 x0))).trans ((e42 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e188 x0).symm : (op (op x0 x0) x0) = (d10 x0)))
  have e190 : ∀ (x0 : M), (d9 (d10 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d9 h)) (e188 x0)) : (d9 (d10 x0)) = (d9 (op (op x0 x0) x0))).trans ((e180 x0 x0) : (d9 (op (op x0 x0) x0)) = x0))
  have e191 : ∀ (x0 : M), (d10 (d9 x0)) = x0 := fun x0 => (((e188 (d9 x0)) : (d10 (d9 x0)) = (op (op (d9 x0) (d9 x0)) (d9 x0))).trans ((e187 (d9 x0) x0) : (op (op (d9 x0) (d9 x0)) (d9 x0)) = x0))
  have e193 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d10 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e190 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d9 (d10 x1)))).trans ((e178 x0 (d10 x1)) : (op (op x0 x0) (d9 (d10 x1))) = (d10 x1)))
  have e195 : ∀ (x0 x1 : M), (d10 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e189 (op (d1 x0 x1) x1)).symm : (d10 (op (d1 x0 x1) x1)) = (d8 (op (d1 x0 x1) x1))).trans ((e155 x0 x1) : (d8 (op (d1 x0 x1) x1)) = x0))
  have e198 : ∀ (x1 x2 : M), (d1 (d10 (op x2 x1)) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d10 (op h x1))) (fun (h : M) => ⟨(d1 h x1), (e195 h x1)⟩) (d1 (d10 (op x2 x1)) x1) x2 (e195 (d10 (op x2 x1)) x1)
  have e199 : ∀ (x0 x1 : M), (d1 (d10 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e198 x1 x0) : (d1 (d10 (op x0 x1)) x1) = x0)
  have e200 : ∀ (x0 x1 : M), (d10 (op x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d10 (op h x1))) (e11 x0 x1).symm) : (d10 (op x0 x1)) = (d10 (op (d1 (i1 x0 x1) x1) x1))).trans ((e195 (i1 x0 x1) x1) : (d10 (op (d1 (i1 x0 x1) x1) x1)) = (i1 x0 x1)))
  have e210 : ∀ (x0 : M), (d1 (d10 (d10 x0)) x0) = (op x0 x0) := fun x0 => (((((((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e189 x0).symm) : (d1 (d10 (d10 x0)) x0) = (d1 (d10 (d8 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e149 x0).symm) : (d1 (d10 (d8 x0)) x0) = (d1 (d10 (d6 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e109 x0).symm) : (d1 (d10 (d6 x0)) x0) = (d1 (d10 (d4 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e59 x0).symm) : (d1 (d10 (d4 x0)) x0) = (d1 (d10 (d3 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e42 x0).symm) : (d1 (d10 (d3 x0)) x0) = (d1 (d10 (op (op x0 x0) x0)) x0))).trans ((e199 (op x0 x0) x0) : (d1 (d10 (op (op x0 x0) x0)) x0) = (op x0 x0)))
  have e211 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (d10 x1) (d9 x1)) := fun x0 x1 => (((e199 (op x0 x0) (d9 x1)).symm : (op x0 x0) = (d1 (d10 (op (op x0 x0) (d9 x1))) (d9 x1))).trans ((congrArg (fun (h : M) => (d1 (d10 h) (d9 x1))) (e178 x0 x1)) : (d1 (d10 (op (op x0 x0) (d9 x1))) (d9 x1)) = (d1 (d10 x1) (d9 x1))))
  have e212 : ∀ (x0 x1 : M), (d9 (i1 x0 x1)) = (op x0 x1) := fun x0 x1 => (((e168 (i1 x0 x1) x1).symm : (d9 (i1 x0 x1)) = (op (d1 (i1 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e11 x0 x1)) : (op (d1 (i1 x0 x1) x1) x1) = (op x0 x1)))
  have e233 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e210 x0).symm : (op x0 x0) = (d1 (d10 (d10 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 (d10 (d10 x0)) h)) (e190 x0).symm) : (d1 (d10 (d10 x0)) x0) = (d1 (d10 (d10 x0)) (d9 (d10 x0))))).trans ((e211 x1 (d10 x0)).symm : (d1 (d10 (d10 x0)) (d9 (d10 x0))) = (op x1 x1)))
  have e241 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 x1) := fun x0 x1 => ((((e233 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e193 x1 (op x1 x1)) : (op (op x1 x1) (op x1 x1)) = (d10 (op x1 x1)))).trans ((e200 x1 x1) : (d10 (op x1 x1)) = (i1 x1 x1)))
  have e242 : ∀ (x0 x1 : M), (i1 x0 x0) = (i1 x1 x1) := fun x0 x1 => ((((e200 x0 x0).symm : (i1 x0 x0) = (d10 (op x0 x0))).trans ((congrArg (fun (h : M) => (d10 h)) (e233 x1 x0).symm) : (d10 (op x0 x0)) = (d10 (op x1 x1)))).trans ((e200 x1 x1) : (d10 (op x1 x1)) = (i1 x1 x1)))
  have e245 : ∀ (x0 x1 : M), (d1 x0 x0) = (op (d10 x0) (i1 x1 x1)) := fun x0 x1 => ((((e9 x0 x0).symm : (d1 x0 x0) = (op (op (op x0 x0) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 x0) x0) h)) (e241 x0 x1)) : (op (op (op x0 x0) x0) (op x0 x0)) = (op (op (op x0 x0) x0) (i1 x1 x1)))).trans ((congrArg (fun (h : M) => (op h (i1 x1 x1))) (e193 x0 x0)) : (op (op (op x0 x0) x0) (i1 x1 x1)) = (op (d10 x0) (i1 x1 x1))))
  have e247 : ∀ (x0 x1 : M), (op (i1 x0 x0) x1) = (d10 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e241 x0 x0).symm) : (op (i1 x0 x0) x1) = (op (op x0 x0) x1)).trans ((e193 x0 x1) : (op (op x0 x0) x1) = (d10 x1)))
  have e250 : ∀ (x0 x1 : M), (d1 (i1 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e242 x1 x0).symm) : (d1 (i1 x0 x0) x1) = (d1 (i1 x1 x1) x1)).trans ((e11 x1 x1) : (d1 (i1 x1 x1) x1) = x1))
  have e259 : ∀ (x0 x1 : M), (op x0 x0) = (d10 (i1 x1 x1)) := fun x0 x1 => (((e233 (i1 x1 x1) x0).symm : (op x0 x0) = (op (i1 x1 x1) (i1 x1 x1))).trans ((e247 x1 (i1 x1 x1)) : (op (i1 x1 x1) (i1 x1 x1)) = (d10 (i1 x1 x1))))
  have e276 : ∀ (x0 : M), (d10 (i1 x0 x0)) = (i1 x0 x0) := fun x0 => ((((((e247 x0 (i1 x0 x0)).symm : (d10 (i1 x0 x0)) = (op (i1 x0 x0) (i1 x0 x0))).trans ((e210 (i1 x0 x0)).symm : (op (i1 x0 x0) (i1 x0 x0)) = (d1 (d10 (d10 (i1 x0 x0))) (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (d1 (d10 h) (i1 x0 x0))) (e259 x0 x0).symm) : (d1 (d10 (d10 (i1 x0 x0))) (i1 x0 x0)) = (d1 (d10 (op x0 x0)) (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 x0))) (e200 x0 x0)) : (d1 (d10 (op x0 x0)) (i1 x0 x0)) = (d1 (i1 x0 x0) (i1 x0 x0)))).trans ((e250 x0 (i1 x0 x0)) : (d1 (i1 x0 x0) (i1 x0 x0)) = (i1 x0 x0)))
  have e286 : ∀ (x0 : M), (op x0 x0) = (i1 x0 x0) := fun x0 => ((((e212 x0 x0).symm : (op x0 x0) = (d9 (i1 x0 x0))).trans ((congrArg (fun (h : M) => (d9 h)) (e276 x0).symm) : (d9 (i1 x0 x0)) = (d9 (d10 (i1 x0 x0))))).trans ((e190 (i1 x0 x0)) : (d9 (d10 (i1 x0 x0))) = (i1 x0 x0)))
  have e288 : ∀ (x0 : M), (op (d1 x0 x0) (d10 x0)) = x0 := fun x0 => ((((((congrArg (fun (h : M) => (op (d1 x0 x0) h)) (e247 x0 x0).symm) : (op (d1 x0 x0) (d10 x0)) = (op (d1 x0 x0) (op (i1 x0 x0) x0))).trans ((congrArg (fun (h : M) => (op (d1 x0 x0) (op h x0))) (e286 x0).symm) : (op (d1 x0 x0) (op (i1 x0 x0) x0)) = (op (d1 x0 x0) (op (op x0 x0) x0)))).trans ((e14 x0 x0) : (op (d1 x0 x0) (op (op x0 x0) x0)) = (d1 (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e286 x0)) : (d1 (op x0 x0) x0) = (d1 (i1 x0 x0) x0))).trans ((e11 x0 x0) : (d1 (i1 x0 x0) x0) = x0))
  have e294 : ∀ (x0 : M), (i1 (d1 x0 x0) (d10 x0)) = (d10 x0) := fun x0 => (((e200 (d1 x0 x0) (d10 x0)).symm : (i1 (d1 x0 x0) (d10 x0)) = (d10 (op (d1 x0 x0) (d10 x0)))).trans ((congrArg (fun (h : M) => (d10 h)) (e288 x0)) : (d10 (op (d1 x0 x0) (d10 x0))) = (d10 x0)))
  have e316 : ∀ (x0 : M), (d1 (d10 x0) (d10 x0)) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h (d10 x0))) (e294 x0).symm) : (d1 (d10 x0) (d10 x0)) = (d1 (i1 (d1 x0 x0) (d10 x0)) (d10 x0))).trans ((e11 (d1 x0 x0) (d10 x0)) : (d1 (i1 (d1 x0 x0) (d10 x0)) (d10 x0)) = (d1 x0 x0)))
  have e327 : ∀ (x0 : M), (d1 (d9 x0) (d9 x0)) = (d1 x0 x0) := fun x0 => ((((e316 (d9 x0)).symm : (d1 (d9 x0) (d9 x0)) = (d1 (d10 (d9 x0)) (d10 (d9 x0)))).trans ((congrArg (fun (h : M) => (d1 h (d10 (d9 x0)))) (e191 x0)) : (d1 (d10 (d9 x0)) (d10 (d9 x0))) = (d1 x0 (d10 (d9 x0))))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e191 x0)) : (d1 x0 (d10 (d9 x0))) = (d1 x0 x0)))
  have e357 : ∀ (x0 x1 : M), (d1 x0 x0) = (op x0 (i1 x1 x1)) := fun x0 x1 => ((((e327 x0).symm : (d1 x0 x0) = (d1 (d9 x0) (d9 x0))).trans ((e245 (d9 x0) x1) : (d1 (d9 x0) (d9 x0)) = (op (d10 (d9 x0)) (i1 x1 x1)))).trans ((congrArg (fun (h : M) => (op h (i1 x1 x1))) (e191 x0)) : (op (d10 (d9 x0)) (i1 x1 x1)) = (op x0 (i1 x1 x1))))
  have e374 : ∀ (x0 x1 : M), (d10 (d1 x0 x0)) = (i1 x0 (i1 x1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d10 h)) (e357 x0 x1)) : (d10 (d1 x0 x0)) = (d10 (op x0 (i1 x1 x1)))).trans ((e200 x0 (i1 x1 x1)) : (d10 (op x0 (i1 x1 x1))) = (i1 x0 (i1 x1 x1))))
  have e517 : ∀ (x0 x1 : M), (d1 (d10 (d1 x0 x0)) (i1 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i1 x1 x1))) (e374 x0 x1)) : (d1 (d10 (d1 x0 x0)) (i1 x1 x1)) = (d1 (i1 x0 (i1 x1 x1)) (i1 x1 x1))).trans ((e11 x0 (i1 x1 x1)) : (d1 (i1 x0 (i1 x1 x1)) (i1 x1 x1)) = x0))
  have e596 : ∀ (x0 : M), (d10 x0) = x0 := fun x0 => ((((e517 (d10 x0) x0).symm : (d10 x0) = (d1 (d10 (d1 (d10 x0) (d10 x0))) (i1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) (i1 x0 x0))) (e316 x0)) : (d1 (d10 (d1 (d10 x0) (d10 x0))) (i1 x0 x0)) = (d1 (d10 (d1 x0 x0)) (i1 x0 x0)))).trans ((e517 x0 x0) : (d1 (d10 (d1 x0 x0)) (i1 x0 x0)) = x0))
  have e607 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x0 x1) := fun x0 x1 => (((e596 (op x0 x1)).symm : (op x0 x1) = (d10 (op x0 x1))).trans ((e200 x0 x1) : (d10 (op x0 x1)) = (i1 x0 x1)))
  have e608 : ∀ (x0 : M), (i1 x0 x0) = (d1 x0 x0) := fun x0 => (((((e607 x0 x0).symm : (i1 x0 x0) = (op x0 x0)).trans ((e210 x0).symm : (op x0 x0) = (d1 (d10 (d10 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e596 x0)) : (d1 (d10 (d10 x0)) x0) = (d1 (d10 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e596 x0)) : (d1 (d10 x0) x0) = (d1 x0 x0)))
  have e612 : ∀ (x0 x1 : M), (d1 (d1 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e608 x0).symm) : (d1 (d1 x0 x0) x1) = (d1 (i1 x0 x0) x1)).trans ((e250 x0 x1) : (d1 (i1 x0 x0) x1) = x1))
  have e613 : ∀ (x0 x1 : M), (d1 x0 x0) = (i1 x0 (d1 x1 x1)) := fun x0 x1 => ((((e357 x0 x1) : (d1 x0 x0) = (op x0 (i1 x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e608 x1)) : (op x0 (i1 x1 x1)) = (op x0 (d1 x1 x1)))).trans ((e607 x0 (d1 x1 x1)) : (op x0 (d1 x1 x1)) = (i1 x0 (d1 x1 x1))))
  have e615 : ∀ (x0 x1 : M), (d1 x0 x0) = x1 := fun x0 x1 => ((((e612 x1 (d1 x0 x0)).symm : (d1 x0 x0) = (d1 (d1 x1 x1) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 x0 x0))) (e613 x1 x0)) : (d1 (d1 x1 x1) (d1 x0 x0)) = (d1 (i1 x1 (d1 x0 x0)) (d1 x0 x0)))).trans ((e11 x1 (d1 x0 x0)) : (d1 (i1 x1 (d1 x0 x0)) (d1 x0 x0)) = x1))
  intro ua ub
  exact (e615 ua ua).symm.trans (e615 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op (op x0 x2) x0) (op x0 x2)) x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

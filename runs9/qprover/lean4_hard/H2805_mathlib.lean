import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x2) (op (op x0 x2) (op x1 (op (op x2 x2) x2))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x2) (op (op x0 x2) (op x1 (op (op x2 x2) x2)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x1) (op x0 (op (op x1 x1) x1)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x1) (op (op x2 x1) (op x0 (op (op x1 x1) x1)))) = x2)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op c900 c910) (op (op c900 c910) (op c900 (op (op c910 c910) c910))))).trans ((congrArg (fun (h : M) => (op (op c900 c910) (op h (op c900 (op (op c910 c910) c910))))) s2_4) : (op (op c900 c910) (op (op c900 c910) (op c900 (op (op c910 c910) c910)))) = (op (op c900 c910) (op (op c901 c910) (op c900 (op (op c910 c910) c910)))))).trans ((s2_3 c900 c910 c901) : (op (op c900 c910) (op (op c901 c910) (op c900 (op (op c910 c910) c910)))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x1) (op x0 (op (op x1 x1) x1)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x1) (op (op x2 x1) (op x0 (op (op x1 x1) x1)))) = x2)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) x3) x1) (op x0 (op (op x1 x1) x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 x1) h)) (fun (h : M) => ⟨(op (op h x1) (op x0 (op (op x1 x1) x1))), (e4 x0 x1 h)⟩) (op (op (op (op x0 x1) x3) x1) (op x0 (op (op x1 x1) x1))) x3 (e4 x0 x1 (op (op x0 x1) x3))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x2) (op x1 (op (op x2 x2) x2))) := ⟨fun x0 x1 x2 => (op (op x0 x2) (op x1 (op (op x2 x2) x2))), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op (op x1 x1) x1))) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((e10 x0 x2 x1).symm : (op (op x0 x1) (op x2 (op (op x1 x1) x1))) = (d1 x0 x2 x1))
  have e12 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e10 x2 x0 x1)) : (op (op x0 x1) (d1 x2 x0 x1)) = (op (op x0 x1) (op (op x2 x1) (op x0 (op (op x1 x1) x1))))).trans ((e4 x0 x1 x2) : (op (op x0 x1) (op (op x2 x1) (op x0 (op (op x1 x1) x1)))) = x2))
  have e13 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => (((e10 (op (op x0 x1) x2) x0 x1) : (d1 (op (op x0 x1) x2) x0 x1) = (op (op (op (op x0 x1) x2) x1) (op x0 (op (op x1 x1) x1)))).trans ((e9 x0 x1 x2) : (op (op (op (op x0 x1) x2) x1) (op x0 (op (op x1 x1) x1))) = x2))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (i1 x0 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (i1 x0 x2) x2))) (e5 x0 x2).symm) : (op x0 (d1 x1 (i1 x0 x2) x2)) = (op (op (i1 x0 x2) x2) (d1 x1 (i1 x0 x2) x2))).trans ((e12 (i1 x0 x2) x2 x1) : (op (op (i1 x0 x2) x2) (d1 x1 (i1 x0 x2) x2)) = x1))
  have e23 : ∀ (x0 x1 x2 : M), (i1 x0 (d1 x0 x1 x2)) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 x0 x1 x2))) (e12 x1 x2 x0).symm) : (i1 x0 (d1 x0 x1 x2)) = (i1 (op (op x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e6 (op x1 x2) (d1 x0 x1 x2)) : (i1 (op (op x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2)) = (op x1 x2)))
  have e37 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x1) x1)) = (d1 (d1 x2 x0 x1) x2 x1) := fun x0 x1 x2 => (((e13 x2 x1 (op x0 (op (op x1 x1) x1))).symm : (op x0 (op (op x1 x1) x1)) = (d1 (op (op x2 x1) (op x0 (op (op x1 x1) x1))) x2 x1)).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e11 x2 x1 x0)) : (d1 (op (op x2 x1) (op x0 (op (op x1 x1) x1))) x2 x1) = (d1 (d1 x2 x0 x1) x2 x1)))
  have e40 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) (i1 x0 x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h (i1 x0 x2) x2), (e22 x0 h x2)⟩) (d1 (op x0 x3) (i1 x0 x2) x2) x3 (e22 x0 (op x0 x3) x2)
  obtain ⟨d2, e41⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (d1 x1 (i1 x0 x1) x1))).trans ((e22 x0 x1 x1) : (op x0 (d1 x1 (i1 x0 x1) x1)) = x1))
  have e44 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e41 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (d1 (op x0 x1) (i1 x0 (op x0 x1)) (op x0 x1))).trans ((e40 x0 (op x0 x1) x1) : (d1 (op x0 x1) (i1 x0 (op x0 x1)) (op x0 x1)) = x1))
  have e51 : ∀ (x0 x1 : M), (i1 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x1))) (e43 x1 x0).symm) : (i1 x0 (d2 x0 x1)) = (i1 (op x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e6 x1 (d2 x0 x1)) : (i1 (op x1 (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e52 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2 (d2 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 x2 (d2 x0 x2)))) (e43 x2 x0).symm) : (op x0 (d1 x1 x2 (d2 x0 x2))) = (op (op x2 (d2 x0 x2)) (d1 x1 x2 (d2 x0 x2)))).trans ((e12 x2 (d2 x0 x2) x1) : (op (op x2 (d2 x0 x2)) (d1 x1 x2 (d2 x0 x2))) = x1))
  have e57 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x1))) (e5 x0 x1).symm) : (d2 x0 (i1 x0 x1)) = (d2 (op (i1 x0 x1) x1) (i1 x0 x1))).trans ((e44 (i1 x0 x1) x1) : (d2 (op (i1 x0 x1) x1) (i1 x0 x1)) = x1))
  have e59 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 x2) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e44 x1 (d1 x0 (i1 x1 x2) x2)).symm : (d1 x0 (i1 x1 x2) x2) = (d2 (op x1 (d1 x0 (i1 x1 x2) x2)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e22 x1 x0 x2)) : (d2 (op x1 (d1 x0 (i1 x1 x2) x2)) x1) = (d2 x0 x1)))
  have e74 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d2 x2 x1)) = (d2 x0 x2) := fun x0 x1 x2 => (((e44 x2 (d1 x0 x1 (d2 x2 x1))).symm : (d1 x0 x1 (d2 x2 x1)) = (d2 (op x2 (d1 x0 x1 (d2 x2 x1))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e52 x2 x0 x1)) : (d2 (op x2 (d1 x0 x1 (d2 x2 x1))) x2) = (d2 x0 x2)))
  have e117 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 (i1 x1 (op (op x2 x2) x2)) x2) x0 x2) = x1 := fun x0 x1 x2 => (((e37 (i1 x1 (op (op x2 x2) x2)) x2 x0).symm : (d1 (d1 x0 (i1 x1 (op (op x2 x2) x2)) x2) x0 x2) = (op (i1 x1 (op (op x2 x2) x2)) (op (op x2 x2) x2))).trans ((e5 x1 (op (op x2 x2) x2)) : (op (i1 x1 (op (op x2 x2) x2)) (op (op x2 x2) x2)) = x1))
  have e147 : ∀ (x0 x2 x3 : M), (d1 x0 (i1 (d1 x3 x0 x2) (op (op x2 x2) x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x0 x2)) (fun (h : M) => ⟨(d1 x0 (i1 h (op (op x2 x2) x2)) x2), (e117 x0 h x2)⟩) (d1 x0 (i1 (d1 x3 x0 x2) (op (op x2 x2) x2)) x2) x3 (e117 x0 (d1 x3 x0 x2) x2)
  obtain ⟨d3, e148⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (d1 x1 (i1 x0 (op (op x2 x2) x2)) x2) := ⟨fun x0 x1 x2 => (d1 x1 (i1 x0 (op (op x2 x2) x2)) x2), fun x0 x1 x2 => rfl⟩
  have e150 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e148 x0 x1 x2)) : (d1 (d3 x0 x1 x2) x1 x2) = (d1 (d1 x1 (i1 x0 (op (op x2 x2) x2)) x2) x1 x2)).trans ((e117 x1 x0 x2) : (d1 (d1 x1 (i1 x0 (op (op x2 x2) x2)) x2) x1 x2) = x0))
  have e152 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 (d1 x1 x0 x2) (op (op x2 x2) x2)) x2) = x1 := fun x0 x1 x2 => ((e147 x0 x2 x1) : (d1 x0 (i1 (d1 x1 x0 x2) (op (op x2 x2) x2)) x2) = x1)
  have e153 : ∀ (x0 x2 x3 : M), (i1 (d1 (d1 x0 x3 x2) x0 x2) (op (op x2 x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 (d1 x0 h x2) x0 x2)) (fun (h : M) => ⟨(i1 h (op (op x2 x2) x2)), (e117 x0 h x2)⟩) (i1 (d1 (d1 x0 x3 x2) x0 x2) (op (op x2 x2) x2)) x3 (e117 x0 (d1 (d1 x0 x3 x2) x0 x2) x2)
  obtain ⟨d4, e154⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i1 x0 (op (op x1 x1) x1)) := ⟨fun x0 x1 => (i1 x0 (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e156 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 (d4 x1 x2) x2) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d1 x0 h x2) x0 x2)) (e154 x1 x2)) : (d1 (d1 x0 (d4 x1 x2) x2) x0 x2) = (d1 (d1 x0 (i1 x1 (op (op x2 x2) x2)) x2) x0 x2)).trans ((e117 x0 x1 x2) : (d1 (d1 x0 (i1 x1 (op (op x2 x2) x2)) x2) x0 x2) = x1))
  have e157 : ∀ (x0 x1 x2 : M), (d4 (d1 (d1 x0 x1 x2) x0 x2) x2) = x1 := fun x0 x1 x2 => (((e154 (d1 (d1 x0 x1 x2) x0 x2) x2) : (d4 (d1 (d1 x0 x1 x2) x0 x2) x2) = (i1 (d1 (d1 x0 x1 x2) x0 x2) (op (op x2 x2) x2))).trans ((e153 x0 x2 x1) : (i1 (d1 (d1 x0 x1 x2) x0 x2) (op (op x2 x2) x2)) = x1))
  have e171 : ∀ (x0 x1 x2 : M), (i1 (d3 x0 x1 x2) x0) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (d3 x0 x1 x2) h)) (e150 x0 x1 x2).symm) : (i1 (d3 x0 x1 x2) x0) = (i1 (d3 x0 x1 x2) (d1 (d3 x0 x1 x2) x1 x2))).trans ((e23 (d3 x0 x1 x2) x1 x2) : (i1 (d3 x0 x1 x2) (d1 (d3 x0 x1 x2) x1 x2)) = (op x1 x2)))
  have e172 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e59 (d3 x0 (i1 x1 x2) x2) x1 x2).symm : (d2 (d3 x0 (i1 x1 x2) x2) x1) = (d1 (d3 x0 (i1 x1 x2) x2) (i1 x1 x2) x2)).trans ((e150 x0 (i1 x1 x2) x2) : (d1 (d3 x0 (i1 x1 x2) x2) (i1 x1 x2) x2) = x0))
  have e201 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 (d4 x3 x2) x2) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 h x2)) (fun (h : M) => ⟨(d1 (d1 x0 h x2) x0 x2), (e157 x0 h x2)⟩) (d1 (d1 x0 (d4 x3 x2) x2) x0 x2) x3 (e157 x0 (d4 x3 x2) x2)
  obtain ⟨d5, e202⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (d1 x0 x0 x1) x0 x1) := ⟨fun x0 x1 => (d1 (d1 x0 x0 x1) x0 x1), fun x0 x1 => rfl⟩
  have e203 : ∀ (x0 x1 : M), (d1 (d1 x0 x0 x1) x0 x1) = (d5 x0 x1) := fun x0 x1 => ((e202 x0 x1).symm : (d1 (d1 x0 x0 x1) x0 x1) = (d5 x0 x1))
  have e204 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e202 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (d1 (d1 x0 x0 x1) x0 x1) x1)).trans ((e157 x0 x0 x1) : (d4 (d1 (d1 x0 x0 x1) x0 x1) x1) = x0))
  have e205 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e202 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (d1 (d1 (d4 x0 x1) (d4 x0 x1) x1) (d4 x0 x1) x1)).trans ((e201 (d4 x0 x1) x1 x0) : (d1 (d1 (d4 x0 x1) (d4 x0 x1) x1) (d4 x0 x1) x1) = x0))
  have e208 : ∀ (x0 x1 x2 : M), (d4 (d1 (d2 x0 x1) x0 x2) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (d1 h x0 x2) x2)) (e59 x0 x1 x2).symm) : (d4 (d1 (d2 x0 x1) x0 x2) x2) = (d4 (d1 (d1 x0 (i1 x1 x2) x2) x0 x2) x2)).trans ((e157 x0 (i1 x1 x2) x2) : (d4 (d1 (d1 x0 (i1 x1 x2) x2) x0 x2) x2) = (i1 x1 x2)))
  have e220 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1 x2) x0 x2) = (d5 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d1 x0 h x2) x0 x2)) (e204 x1 x2).symm) : (d1 (d1 x0 x1 x2) x0 x2) = (d1 (d1 x0 (d4 (d5 x1 x2) x2) x2) x0 x2)).trans ((e156 x0 (d5 x1 x2) x2) : (d1 (d1 x0 (d4 (d5 x1 x2) x2) x2) x0 x2) = (d5 x1 x2)))
  have e229 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d5 x0 (d2 x1 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e74 x0 x0 x1).symm) : (d2 (d2 x0 x1) x1) = (d2 (d1 x0 x0 (d2 x1 x0)) x1)).trans ((e74 (d1 x0 x0 (d2 x1 x0)) x0 x1).symm : (d2 (d1 x0 x0 (d2 x1 x0)) x1) = (d1 (d1 x0 x0 (d2 x1 x0)) x0 (d2 x1 x0)))).trans ((e203 x0 (d2 x1 x0)) : (d1 (d1 x0 x0 (d2 x1 x0)) x0 (d2 x1 x0)) = (d5 x0 (d2 x1 x0))))
  have e251 : ∀ (x1 x2 x3 : M), (d3 (d2 x3 x1) (i1 x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d3 h (i1 x1 x2) x2), (e172 h x1 x2)⟩) (d3 (d2 x3 x1) (i1 x1 x2) x2) x3 (e172 (d2 x3 x1) x1 x2)
  obtain ⟨d6, e252⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d3 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (d3 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e254 : ∀ (x0 x1 : M), (d2 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e252 x0 x1)) : (d2 (d6 x0 x1) x1) = (d2 (d3 x0 (i1 x1 x0) x0) x1)).trans ((e172 x0 x1 x0) : (d2 (d3 x0 (i1 x1 x0) x0) x1) = x0))
  have e255 : ∀ (x0 x1 : M), (d6 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e252 (d2 x0 x1) x1) : (d6 (d2 x0 x1) x1) = (d3 (d2 x0 x1) (i1 x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e251 x1 (d2 x0 x1) x0) : (d3 (d2 x0 x1) (i1 x1 (d2 x0 x1)) (d2 x0 x1)) = x0))
  have e260 : ∀ (x0 x1 : M), (op x0 x1) = (d6 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e254 x1 x0).symm) : (op x0 x1) = (op x0 (d2 (d6 x1 x0) x0))).trans ((e43 x0 (d6 x1 x0)) : (op x0 (d2 (d6 x1 x0) x0)) = (d6 x1 x0)))
  have e265 : ∀ (x0 x1 : M), (d6 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (i1 x1 x0))) (e57 x1 x0).symm) : (d6 x0 (i1 x1 x0)) = (d6 (d2 x1 (i1 x1 x0)) (i1 x1 x0))).trans ((e255 x1 (i1 x1 x0)) : (d6 (d2 x1 (i1 x1 x0)) (i1 x1 x0)) = x1))
  have e277 : ∀ (x0 x1 x2 : M), (d6 x0 (d6 x1 x2)) = (d3 x0 x2 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d6 x0 h)) (e260 x2 x1).symm) : (d6 x0 (d6 x1 x2)) = (d6 x0 (op x2 x1))).trans ((congrArg (fun (h : M) => (d6 x0 h)) (e171 x0 x2 x1).symm) : (d6 x0 (op x2 x1)) = (d6 x0 (i1 (d3 x0 x2 x1) x0)))).trans ((e265 x0 (d3 x0 x2 x1)) : (d6 x0 (i1 (d3 x0 x2 x1) x0)) = (d3 x0 x2 x1)))
  have e319 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 (d1 x1 x0 x2) (d3 x2 x2 x2)) x2) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d1 x0 (i1 (d1 x1 x0 x2) h) x2)) (e277 x2 x2 x2).symm) : (d1 x0 (i1 (d1 x1 x0 x2) (d3 x2 x2 x2)) x2) = (d1 x0 (i1 (d1 x1 x0 x2) (d6 x2 (d6 x2 x2))) x2)).trans ((congrArg (fun (h : M) => (d1 x0 (i1 (d1 x1 x0 x2) h) x2)) (e260 (d6 x2 x2) x2).symm) : (d1 x0 (i1 (d1 x1 x0 x2) (d6 x2 (d6 x2 x2))) x2) = (d1 x0 (i1 (d1 x1 x0 x2) (op (d6 x2 x2) x2)) x2))).trans ((congrArg (fun (h : M) => (d1 x0 (i1 (d1 x1 x0 x2) (op h x2)) x2)) (e260 x2 x2).symm) : (d1 x0 (i1 (d1 x1 x0 x2) (op (d6 x2 x2) x2)) x2) = (d1 x0 (i1 (d1 x1 x0 x2) (op (op x2 x2) x2)) x2))).trans ((e152 x0 x1 x2) : (d1 x0 (i1 (d1 x1 x0 x2) (op (op x2 x2) x2)) x2) = x1))
  have e320 : ∀ (x0 x2 x3 : M), (i1 (d1 (d1 x0 x3 x2) x0 x2) (d3 x2 x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 x0 h x2)) (fun (h : M) => ⟨(i1 (d1 h x0 x2) (d3 x2 x2 x2)), (e319 x0 h x2)⟩) (i1 (d1 (d1 x0 x3 x2) x0 x2) (d3 x2 x2 x2)) x3 (e319 x0 (d1 x0 x3 x2) x2)
  have e321 : ∀ (x0 x1 x2 : M), (i1 (d1 (d1 x0 x1 x2) x0 x2) (d3 x2 x2 x2)) = x1 := fun x0 x1 x2 => ((e320 x0 x2 x1) : (i1 (d1 (d1 x0 x1 x2) x0 x2) (d3 x2 x2 x2)) = x1)
  have e343 : ∀ (x0 x1 : M), (i1 x0 (d3 x1 x1 x1)) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d3 x1 x1 x1))) (e156 x0 x0 x1).symm) : (i1 x0 (d3 x1 x1 x1)) = (i1 (d1 (d1 x0 (d4 x0 x1) x1) x0 x1) (d3 x1 x1 x1))).trans ((e321 x0 (d4 x0 x1) x1) : (i1 (d1 (d1 x0 (d4 x0 x1) x1) x0 x1) (d3 x1 x1 x1)) = (d4 x0 x1)))
  have e361 : ∀ (x0 x1 : M), (d3 x0 x0 x0) = (d2 x1 (d4 x1 x0)) := fun x0 x1 => (((e57 x1 (d3 x0 x0 x0)).symm : (d3 x0 x0 x0) = (d2 x1 (i1 x1 (d3 x0 x0 x0)))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e343 x1 x0)) : (d2 x1 (i1 x1 (d3 x0 x0 x0))) = (d2 x1 (d4 x1 x0))))
  have e367 : ∀ (x0 x1 : M), (d1 (d2 x0 (d4 x0 x1)) x1 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1 x1)) (e361 x1 x0).symm) : (d1 (d2 x0 (d4 x0 x1)) x1 x1) = (d1 (d3 x1 x1 x1) x1 x1)).trans ((e150 x1 x1 x1) : (d1 (d3 x1 x1 x1) x1 x1) = x1))
  have e368 : ∀ (x0 x1 : M), (d3 x0 x0 x0) = (d2 (d5 x1 x0) x1) := fun x0 x1 => (((e361 x0 (d5 x1 x0)) : (d3 x0 x0 x0) = (d2 (d5 x1 x0) (d4 (d5 x1 x0) x0))).trans ((congrArg (fun (h : M) => (d2 (d5 x1 x0) h)) (e204 x1 x0)) : (d2 (d5 x1 x0) (d4 (d5 x1 x0) x0)) = (d2 (d5 x1 x0) x1)))
  have e384 : ∀ (x0 x1 x2 : M), (i1 x0 (d2 (d5 x1 x2) x1)) = (d4 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 x0 h)) (e368 x2 x1).symm) : (i1 x0 (d2 (d5 x1 x2) x1)) = (i1 x0 (d3 x2 x2 x2))).trans ((e343 x0 x2) : (i1 x0 (d3 x2 x2 x2)) = (d4 x0 x2)))
  have e424 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) (d5 x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d2 x0 x1) h)) (e229 x0 x1).symm) : (i1 (d2 x0 x1) (d5 x0 (d2 x1 x0))) = (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1))).trans ((e51 (d2 x0 x1) x1) : (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1)) = x1))
  have e428 : ∀ (x0 x1 : M), (d6 (d5 x0 (d2 x1 x0)) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e229 x0 x1).symm) : (d6 (d5 x0 (d2 x1 x0)) x1) = (d6 (d2 (d2 x0 x1) x1) x1)).trans ((e255 (d2 x0 x1) x1) : (d6 (d2 (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e597 : ∀ (x0 : M), (i1 (d4 x0 x0) x0) = (d4 x0 x0) := fun x0 => (((e208 x0 (d4 x0 x0) x0).symm : (i1 (d4 x0 x0) x0) = (d4 (d1 (d2 x0 (d4 x0 x0)) x0 x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e367 x0 x0)) : (d4 (d1 (d2 x0 (d4 x0 x0)) x0 x0) x0) = (d4 x0 x0)))
  have e614 : ∀ (x0 : M), (d2 (d4 x0 x0) (d4 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 (d4 x0 x0) h)) (e597 x0).symm) : (d2 (d4 x0 x0) (d4 x0 x0)) = (d2 (d4 x0 x0) (i1 (d4 x0 x0) x0))).trans ((e57 (d4 x0 x0) x0) : (d2 (d4 x0 x0) (i1 (d4 x0 x0) x0)) = x0))
  have e622 : ∀ (x0 : M), (d3 x0 x0 x0) = x0 := fun x0 => ((((((e361 x0 x0) : (d3 x0 x0 x0) = (d2 x0 (d4 x0 x0))).trans ((congrArg (fun (h : M) => (d2 h (d4 x0 x0))) (e614 x0).symm) : (d2 x0 (d4 x0 x0)) = (d2 (d2 (d4 x0 x0) (d4 x0 x0)) (d4 x0 x0)))).trans ((e229 (d4 x0 x0) (d4 x0 x0)) : (d2 (d2 (d4 x0 x0) (d4 x0 x0)) (d4 x0 x0)) = (d5 (d4 x0 x0) (d2 (d4 x0 x0) (d4 x0 x0))))).trans ((congrArg (fun (h : M) => (d5 (d4 x0 x0) h)) (e614 x0)) : (d5 (d4 x0 x0) (d2 (d4 x0 x0) (d4 x0 x0))) = (d5 (d4 x0 x0) x0))).trans ((e205 x0 x0) : (d5 (d4 x0 x0) x0) = x0))
  have e623 : ∀ (x0 : M), (i1 x0 x0) = (d4 x0 x0) := fun x0 => (((((congrArg (fun (h : M) => (i1 x0 h)) (e205 x0 x0).symm) : (i1 x0 x0) = (i1 x0 (d5 (d4 x0 x0) x0))).trans ((congrArg (fun (h : M) => (i1 x0 (d5 (d4 x0 x0) h))) (e614 x0).symm) : (i1 x0 (d5 (d4 x0 x0) x0)) = (i1 x0 (d5 (d4 x0 x0) (d2 (d4 x0 x0) (d4 x0 x0)))))).trans ((congrArg (fun (h : M) => (i1 h (d5 (d4 x0 x0) (d2 (d4 x0 x0) (d4 x0 x0))))) (e614 x0).symm) : (i1 x0 (d5 (d4 x0 x0) (d2 (d4 x0 x0) (d4 x0 x0)))) = (i1 (d2 (d4 x0 x0) (d4 x0 x0)) (d5 (d4 x0 x0) (d2 (d4 x0 x0) (d4 x0 x0)))))).trans ((e424 (d4 x0 x0) (d4 x0 x0)) : (i1 (d2 (d4 x0 x0) (d4 x0 x0)) (d5 (d4 x0 x0) (d2 (d4 x0 x0) (d4 x0 x0)))) = (d4 x0 x0)))
  have e627 : ∀ (x0 : M), (d1 x0 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h x0 x0)) (e622 x0).symm) : (d1 x0 x0 x0) = (d1 (d3 x0 x0 x0) x0 x0)).trans ((e150 x0 x0 x0) : (d1 (d3 x0 x0 x0) x0 x0) = x0))
  have e631 : ∀ (x0 : M), (d5 x0 x0) = x0 := fun x0 => ((((e220 x0 x0 x0).symm : (d5 x0 x0) = (d1 (d1 x0 x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e627 x0)) : (d1 (d1 x0 x0 x0) x0 x0) = (d1 x0 x0 x0))).trans ((e627 x0) : (d1 x0 x0 x0) = x0))
  have e632 : ∀ (x0 : M), (d4 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h x0)) (e631 x0).symm) : (d4 x0 x0) = (d4 (d5 x0 x0) x0)).trans ((e204 x0 x0) : (d4 (d5 x0 x0) x0) = x0))
  have e635 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x1)) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 (d2 h x1))) (e631 x1).symm) : (i1 x0 (d2 x1 x1)) = (i1 x0 (d2 (d5 x1 x1) x1))).trans ((e384 x0 x1 x1) : (i1 x0 (d2 (d5 x1 x1) x1)) = (d4 x0 x1)))
  have e642 : ∀ (x0 : M), (i1 x0 x0) = x0 := fun x0 => (((e623 x0) : (i1 x0 x0) = (d4 x0 x0)).trans ((e632 x0) : (d4 x0 x0) = x0))
  have e643 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 x0 h)) (e642 x0).symm) : (d2 x0 x0) = (d2 x0 (i1 x0 x0))).trans ((e57 x0 x0) : (d2 x0 (i1 x0 x0)) = x0))
  have e645 : ∀ (x0 : M), (d6 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d6 x0 h)) (e642 x0).symm) : (d6 x0 x0) = (d6 x0 (i1 x0 x0))).trans ((e265 x0 x0) : (d6 x0 (i1 x0 x0)) = x0))
  have e710 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e643 x1).symm) : (i1 x0 x1) = (i1 x0 (d2 x1 x1))).trans ((e635 x0 x1) : (i1 x0 (d2 x1 x1)) = (d4 x0 x1)))
  have e711 : ∀ (x0 x1 : M), (d4 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((e710 x0 (d2 x0 x1)).symm : (d4 x0 (d2 x0 x1)) = (i1 x0 (d2 x0 x1))).trans ((e51 x0 x1) : (i1 x0 (d2 x0 x1)) = x1))
  have e712 : ∀ (x0 x2 : M), (d2 x0 (d4 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d2 x0 h), (e711 x0 h)⟩) (d2 x0 (d4 x0 x2)) x2 (e711 x0 (d4 x0 x2))
  have e713 : ∀ (x0 x1 : M), (d2 x0 (d4 x0 x1)) = x1 := fun x0 x1 => ((e712 x0 x1) : (d2 x0 (d4 x0 x1)) = x1)
  have e738 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x0) = x0 := fun x0 x1 => (((((e428 (d4 x0 x1) x0).symm : (d2 (d4 x0 x1) x0) = (d6 (d5 (d4 x0 x1) (d2 x0 (d4 x0 x1))) x0)).trans ((congrArg (fun (h : M) => (d6 (d5 (d4 x0 x1) h) x0)) (e713 x0 x1)) : (d6 (d5 (d4 x0 x1) (d2 x0 (d4 x0 x1))) x0) = (d6 (d5 (d4 x0 x1) x1) x0))).trans ((congrArg (fun (h : M) => (d6 h x0)) (e205 x0 x1)) : (d6 (d5 (d4 x0 x1) x1) x0) = (d6 x0 x0))).trans ((e645 x0) : (d6 x0 x0) = x0))
  have e773 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e711 x1 x0).symm) : (d2 x0 x1) = (d2 (d4 x1 (d2 x1 x0)) x1)).trans ((e738 x1 (d2 x1 x0)) : (d2 (d4 x1 (d2 x1 x0)) x1) = x1))
  have e777 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e773 (d6 x1 x0) x0).symm : x0 = (d2 (d6 x1 x0) x0)).trans ((e254 x1 x0) : (d2 (d6 x1 x0) x0) = x1))
  intro ua ub
  exact (e777 ua ua).symm.trans (e777 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x2) (op (op x0 x2) (op x1 (op (op x2 x2) x2))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

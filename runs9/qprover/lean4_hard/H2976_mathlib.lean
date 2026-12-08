import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x1 x2) (op (op x0 (op x3 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x1 x2) (op (op x0 (op x3 x0)) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op x0 x1) (op (op x2 (op x3 x2)) (op x0 x0)))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 x0) (op (op x0 x1) (op (op x2 (op x3 x2)) (op x0 x0)))) = x2)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c910).symm : c900 = (op (op c900 c900) (op (op c900 c900) (op (op c900 (op c910 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op c900 c900) (op h (op c900 c900))))) s2_4) : (op (op c900 c900) (op (op c900 c900) (op (op c900 (op c910 c900)) (op c900 c900)))) = (op (op c900 c900) (op (op c900 c900) (op (op c901 (op c910 c901)) (op c900 c900)))))).trans ((s2_3 c900 c900 c901 c910) : (op (op c900 c900) (op (op c900 c900) (op (op c901 (op c910 c901)) (op c900 c900)))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op x0 x1) (op (op x2 (op x3 x2)) (op x0 x0)))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 x0) (op (op x0 x1) (op (op x2 (op x3 x2)) (op x0 x0)))) = x2)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x1 x3 x4 : M), (op (op x0 x1) (op (op (op (op x0 x0) x4) (op x3 (op (op x0 x0) x4))) (op x0 x0))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op x0 x1) (op (op h (op x3 h)) (op x0 x0))), (e4 x0 x1 h x3)⟩) (op (op x0 x1) (op (op (op (op x0 x0) x4) (op x3 (op (op x0 x0) x4))) (op x0 x0))) x4 (e4 x0 x1 (op (op x0 x0) x4) x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op (op x0 (op x0 x0)) (op x1 x1))) := ⟨fun x0 x1 => (op (op x1 x0) (op (op x0 (op x0 x0)) (op x1 x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x1 (op x1 x1)) (op x0 x0))) = (d1 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op (op x0 x1) (op (op x1 (op x1 x1)) (op x0 x0))) = (d1 x1 x0))
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op x0 x1) (op (op x1 (op x1 x1)) (op x0 x0))))).trans ((e4 x0 x1 x1 x1) : (op (op x0 x0) (op (op x0 x1) (op (op x1 (op x1 x1)) (op x0 x0)))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op x0 (op (op x0 x0) x1)) (op (op (op (op x0 x0) x1) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) (op x0 x0)))).trans ((e9 x0 (op (op x0 x0) x1) (op (op x0 x0) x1) x1) : (op (op x0 (op (op x0 x0) x1)) (op (op (op (op x0 x0) x1) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) (op x0 x0))) = x1))
  have e21 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1) = (op (op x2 x2) (op (op x2 x3) (op x0 (op x2 x2)))) := fun x0 x1 x2 x3 => (((e4 x2 x3 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (op x2 x2) (op (op x2 x3) (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op x2 x2))))).trans ((congrArg (fun (h : M) => (op (op x2 x2) (op (op x2 x3) (op h (op x2 x2))))) (e5 x0 x1)) : (op (op x2 x2) (op (op x2 x3) (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op x2 x2)))) = (op (op x2 x2) (op (op x2 x3) (op x0 (op x2 x2))))))
  have e26 : ∀ (x0 x1 : M), (i1 (op (d1 x0 x1) x0) (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (d1 x0 x1) h) (op x1 x1))) (e12 x1 x0).symm) : (i1 (op (d1 x0 x1) x0) (op x1 x1)) = (i1 (op (d1 x0 x1) (op (op x1 x1) (d1 x0 x1))) (op x1 x1))).trans ((e6 (d1 x0 x1) (op x1 x1)) : (i1 (op (d1 x0 x1) (op (op x1 x1) (d1 x0 x1))) (op x1 x1)) = (d1 x0 x1)))
  have e30 : ∀ (x0 : M), (i1 (d1 x0 x0) (op x0 (op x0 x0))) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h (op x0 (op x0 x0)))) (e11 x0 x0).symm) : (i1 (d1 x0 x0) (op x0 (op x0 x0))) = (i1 (op (op x0 x0) (op (op x0 (op x0 x0)) (op x0 x0))) (op x0 (op x0 x0)))).trans ((e6 (op x0 x0) (op x0 (op x0 x0))) : (i1 (op (op x0 x0) (op (op x0 (op x0 x0)) (op x0 x0))) (op x0 (op x0 x0))) = (op x0 x0)))
  have e67 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => (((e21 (op x0 (op x1 x0)) x2 x0 x0) : (i1 (op x0 (op x1 x0)) x2) = (op (op x0 x0) (op (op x0 x0) (op (op x0 (op x1 x0)) (op x0 x0))))).trans ((e4 x0 x0 x0 x1) : (op (op x0 x0) (op (op x0 x0) (op (op x0 (op x1 x0)) (op x0 x0)))) = x0))
  have e79 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2) (op x1 (i1 x3 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op h (op x1 h)), (e67 h x1 x2)⟩) (op (i1 x3 x2) (op x1 (i1 x3 x2))) x3 (e67 (i1 x3 x2) x1 x2)
  obtain ⟨d2, e80⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e82 : ∀ (x0 x1 : M), (i1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e80 x0)) : (i1 (d2 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e67 x0 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e83 : ∀ (x0 x1 : M), (d2 (i1 x0 x1)) = x0 := fun x0 x1 => (((e80 (i1 x0 x1)) : (d2 (i1 x0 x1)) = (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e79 (i1 x0 x1) x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1))) = x0))
  have e84 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1) (op x2 (i1 x0 x1))) = x0 := fun x0 x1 x2 => ((e79 x2 x1 x0) : (op (i1 x0 x1) (op x2 (i1 x0 x1))) = x0)
  have e85 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1)) (e5 x0 x2).symm) : (i1 x0 x1) = (i1 (op (i1 x0 x2) (op x2 (i1 x0 x2))) x1)).trans ((e67 (i1 x0 x2) x2 x1) : (i1 (op (i1 x0 x2) (op x2 (i1 x0 x2))) x1) = (i1 x0 x2)))
  have e96 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d2 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e82 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (i1 (d2 x0) x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 (i1 (d2 x0) x1)))) (e82 x0 x1).symm) : (op x0 (op x1 (i1 (d2 x0) x1))) = (op (i1 (d2 x0) x1) (op x1 (i1 (d2 x0) x1))))).trans ((e5 (d2 x0) x1) : (op (i1 (d2 x0) x1) (op x1 (i1 (d2 x0) x1))) = (d2 x0)))
  have e101 : ∀ (x0 x1 : M), (op (d1 x0 x1) x0) = (d2 (d1 x0 x1)) := fun x0 x1 => (((e83 (op (d1 x0 x1) x0) (op x1 x1)).symm : (op (d1 x0 x1) x0) = (d2 (i1 (op (d1 x0 x1) x0) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d2 h)) (e26 x0 x1)) : (d2 (i1 (op (d1 x0 x1) x0) (op x1 x1))) = (d2 (d1 x0 x1))))
  have e102 : ∀ (x0 : M), (d2 (op x0 x0)) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e30 x0).symm) : (d2 (op x0 x0)) = (d2 (i1 (d1 x0 x0) (op x0 (op x0 x0))))).trans ((e83 (d1 x0 x0) (op x0 (op x0 x0))) : (d2 (i1 (d1 x0 x0) (op x0 (op x0 x0)))) = (d1 x0 x0)))
  have e122 : ∀ (x0 x1 x2 x3 : M), (op (i1 x0 x1) (op x2 (i1 x0 x3))) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x2 (i1 x0 x3)))) (e85 x0 x3 x1).symm) : (op (i1 x0 x1) (op x2 (i1 x0 x3))) = (op (i1 x0 x3) (op x2 (i1 x0 x3)))).trans ((e84 x0 x3 x2) : (op (i1 x0 x3) (op x2 (i1 x0 x3))) = x0))
  have e126 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (op x2 x2) (d2 (op x2 x2))) := fun x0 x1 x2 => (((e21 x0 x1 x2 x2) : (i1 x0 x1) = (op (op x2 x2) (op (op x2 x2) (op x0 (op x2 x2))))).trans ((congrArg (fun (h : M) => (op (op x2 x2) h)) (e96 (op x2 x2) x0)) : (op (op x2 x2) (op (op x2 x2) (op x0 (op x2 x2)))) = (op (op x2 x2) (d2 (op x2 x2)))))
  have e127 : ∀ (x0 x1 : M), (op (op x0 x1) (d2 x1)) = (d2 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e96 x1 x0).symm) : (op (op x0 x1) (d2 x1)) = (op (op x0 x1) (op x1 (op x0 x1)))).trans ((e96 (op x0 x1) x1) : (op (op x0 x1) (op x1 (op x0 x1))) = (d2 (op x0 x1))))
  have e141 : ∀ (x0 : M), (d1 (d1 x0 x0) x0) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (d1 h x0)) (e102 x0).symm) : (d1 (d1 x0 x0) x0) = (d1 (d2 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e127 x0 x0).symm) : (d1 (d2 (op x0 x0)) x0) = (d1 (op (op x0 x0) (d2 x0)) x0))).trans ((e13 x0 (d2 x0)) : (d1 (op (op x0 x0) (d2 x0)) x0) = (d2 x0)))
  have e148 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 (i1 x0 x2)))) = (d2 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h (d2 (op x1 (i1 x0 x2))))) (e122 x0 x0 x1 x2).symm) : (op x0 (d2 (op x1 (i1 x0 x2)))) = (op (op (i1 x0 x0) (op x1 (i1 x0 x2))) (d2 (op x1 (i1 x0 x2))))).trans ((e127 (i1 x0 x0) (op x1 (i1 x0 x2))) : (op (op (i1 x0 x0) (op x1 (i1 x0 x2))) (d2 (op x1 (i1 x0 x2)))) = (d2 (op (i1 x0 x0) (op x1 (i1 x0 x2)))))).trans ((congrArg (fun (h : M) => (d2 h)) (e122 x0 x0 x1 x2)) : (d2 (op (i1 x0 x0) (op x1 (i1 x0 x2)))) = (d2 x0)))
  have e164 : ∀ (x0 x1 x2 : M), (d2 (op x0 (i1 (op x1 x1) x2))) = (d2 x1) := fun x0 x1 x2 => (((((e13 x1 (d2 (op x0 (i1 (op x1 x1) x2)))).symm : (d2 (op x0 (i1 (op x1 x1) x2))) = (d1 (op (op x1 x1) (d2 (op x0 (i1 (op x1 x1) x2)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e148 (op x1 x1) x0 x2)) : (d1 (op (op x1 x1) (d2 (op x0 (i1 (op x1 x1) x2)))) x1) = (d1 (d2 (op x1 x1)) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e102 x1)) : (d1 (d2 (op x1 x1)) x1) = (d1 (d1 x1 x1) x1))).trans ((e141 x1) : (d1 (d1 x1 x1) x1) = (d2 x1)))
  have e170 : ∀ (x0 x1 x2 : M), (op x0 (i1 (op x1 x1) x2)) = x1 := fun x0 x1 x2 => ((((e82 (op x0 (i1 (op x1 x1) x2)) x0).symm : (op x0 (i1 (op x1 x1) x2)) = (i1 (d2 (op x0 (i1 (op x1 x1) x2))) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e164 x0 x1 x2)) : (i1 (d2 (op x0 (i1 (op x1 x1) x2))) x0) = (i1 (d2 x1) x0))).trans ((e82 x1 x0) : (i1 (d2 x1) x0) = x1))
  have e176 : ∀ (x0 x2 x3 : M), (i1 (op (op x0 x3) (op x0 x3)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i1 (op h h) x2), (e170 x0 h x2)⟩) (i1 (op (op x0 x3) (op x0 x3)) x2) x3 (e170 x0 (op x0 x3) x2)
  obtain ⟨d3, e177⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i1 (op x0 x0) x0) := ⟨fun x0 => (i1 (op x0 x0) x0), fun x0 => rfl⟩
  have e179 : ∀ (x0 x1 : M), (op x0 (d3 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e177 x1)) : (op x0 (d3 x1)) = (op x0 (i1 (op x1 x1) x1))).trans ((e170 x0 x1 x1) : (op x0 (i1 (op x1 x1) x1)) = x1))
  have e180 : ∀ (x0 x1 : M), (d3 (op x0 x1)) = x1 := fun x0 x1 => (((e177 (op x0 x1)) : (d3 (op x0 x1)) = (i1 (op (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((e176 x0 (op x0 x1) x1) : (i1 (op (op x0 x1) (op x0 x1)) (op x0 x1)) = x1))
  have e197 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e179 (op x1 x1) x0).symm) : (d1 x0 x1) = (d1 (op (op x1 x1) (d3 x0)) x1)).trans ((e13 x1 (d3 x0)) : (d1 (op (op x1 x1) (d3 x0)) x1) = (d3 x0)))
  have e202 : ∀ (x0 x1 : M), (d2 (d1 (d3 x0) x1)) = x0 := fun x0 x1 => (((e101 (d3 x0) x1).symm : (d2 (d1 (d3 x0) x1)) = (op (d1 (d3 x0) x1) (d3 x0))).trans ((e179 (d1 (d3 x0) x1) x0) : (op (d1 (d3 x0) x1) (d3 x0)) = x0))
  have e208 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d2 x1)) := fun x0 x1 => (((e180 x1 (op x0 x1)).symm : (op x0 x1) = (d3 (op x1 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e96 x1 x0)) : (d3 (op x1 (op x0 x1))) = (d3 (d2 x1))))
  have e233 : ∀ (x0 : M), (d2 (d3 (d3 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e197 (d3 x0) x0).symm) : (d2 (d3 (d3 x0))) = (d2 (d1 (d3 x0) x0))).trans ((e202 x0 x0) : (d2 (d1 (d3 x0) x0)) = x0))
  have e234 : ∀ (x1 : M), (d3 (d3 (d2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(d3 (d3 h)), (e233 h)⟩) (d3 (d3 (d2 x1))) x1 (e233 (d2 x1))
  have e235 : ∀ (x0 : M), (d3 (d3 (d2 x0))) = x0 := fun x0 => ((e234 x0) : (d3 (d3 (d2 x0))) = x0)
  have e238 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e233 x0).symm) : (i1 x0 x1) = (i1 (d2 (d3 (d3 x0))) x1)).trans ((e82 (d3 (d3 x0)) x1) : (i1 (d2 (d3 (d3 x0))) x1) = (d3 (d3 x0))))
  have e242 : ∀ (x0 : M), (d2 (d3 x0)) = (d3 (d2 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 (d3 h))) (e235 x0).symm) : (d2 (d3 x0)) = (d2 (d3 (d3 (d3 (d2 x0)))))).trans ((e233 (d3 (d2 x0))) : (d2 (d3 (d3 (d3 (d2 x0))))) = (d3 (d2 x0))))
  have e243 : ∀ (x0 : M), (d3 (d2 (d2 x0))) = (d3 x0) := fun x0 => (((((e242 (d2 x0)).symm : (d3 (d2 (d2 x0))) = (d2 (d3 (d2 x0)))).trans ((congrArg (fun (h : M) => (d2 h)) (e208 x0 x0).symm) : (d2 (d3 (d2 x0))) = (d2 (op x0 x0)))).trans ((e102 x0) : (d2 (op x0 x0)) = (d1 x0 x0))).trans ((e197 x0 x0) : (d1 x0 x0) = (d3 x0)))
  have e244 : ∀ (x0 : M), (d3 (d3 x0)) = (d2 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e243 x0).symm) : (d3 (d3 x0)) = (d3 (d3 (d2 (d2 x0))))).trans ((e235 (d2 x0)) : (d3 (d3 (d2 (d2 x0)))) = (d2 x0)))
  have e246 : ∀ (x0 : M), (d2 (d2 x0)) = x0 := fun x0 => (((e244 (d2 x0)).symm : (d2 (d2 x0)) = (d3 (d3 (d2 x0)))).trans ((e235 x0) : (d3 (d3 (d2 x0))) = x0))
  have e248 : ∀ (x0 x1 : M), (d2 x0) = x1 := fun x0 x1 => ((((((((((((e244 x0).symm : (d2 x0) = (d3 (d3 x0))).trans ((e238 x0 x0).symm : (d3 (d3 x0)) = (i1 x0 x0))).trans ((e126 x0 x0 x1) : (i1 x0 x0) = (op (op x1 x1) (d2 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op h (d2 (op x1 x1)))) (e208 x1 x1)) : (op (op x1 x1) (d2 (op x1 x1))) = (op (d3 (d2 x1)) (d2 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op (d3 (d2 x1)) (d2 h))) (e208 x1 x1)) : (op (d3 (d2 x1)) (d2 (op x1 x1))) = (op (d3 (d2 x1)) (d2 (d3 (d2 x1)))))).trans ((congrArg (fun (h : M) => (op (d3 (d2 x1)) h)) (e242 (d2 x1))) : (op (d3 (d2 x1)) (d2 (d3 (d2 x1)))) = (op (d3 (d2 x1)) (d3 (d2 (d2 x1)))))).trans ((congrArg (fun (h : M) => (op (d3 (d2 x1)) (d3 h))) (e246 x1)) : (op (d3 (d2 x1)) (d3 (d2 (d2 x1)))) = (op (d3 (d2 x1)) (d3 x1)))).trans ((e208 (d3 (d2 x1)) (d3 x1)) : (op (d3 (d2 x1)) (d3 x1)) = (d3 (d2 (d3 x1))))).trans ((congrArg (fun (h : M) => (d3 h)) (e242 x1)) : (d3 (d2 (d3 x1))) = (d3 (d3 (d2 x1))))).trans ((e244 (d2 x1)) : (d3 (d3 (d2 x1))) = (d2 (d2 x1)))).trans ((e246 x1) : (d2 (d2 x1)) = x1))
  intro ua ub
  exact (e248 ua ua).symm.trans (e248 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x1 x2) (op (op x0 (op x3 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

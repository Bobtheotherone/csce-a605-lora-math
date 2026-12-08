import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 (op x1 x2)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 (op x1 x2)) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 (op x0 x2)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 (op x0 x2)) (op x0 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 h) (op x0 x0))))) (s2_3 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op x0 (op (op x2 x0) (op (op x2 (op x0 x0)) (op x0 x0))))) (op x0 x0))))).trans ((s2_3 x0 x1 (op (op x2 x0) (op (op x2 (op x0 x0)) (op x0 x0)))) : (op x0 (op (op x1 x0) (op (op x1 (op x0 (op (op x2 x0) (op (op x2 (op x0 x0)) (op x0 x0))))) (op x0 x0)))) = x1))
    have s2_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s2_8 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0))))).trans ((s2_8 x0 x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0)))) = x1))
    have s2_12 : c900 = c901 := ((((s2_11 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 (op c910 c910))))) s2_4) : (op c910 (op (op c900 c910) (op c900 (op c910 c910)))) = (op c910 (op (op c901 c910) (op c900 (op c910 c910)))))).trans ((s2_11 c910 c901 c900) : (op c910 (op (op c901 c910) (op c900 (op c910 c910)))) = c901))
    exact (s2_12 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 (op x0 x2)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 (op x0 x2)) (op x0 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 h) (op x0 x0))))) (s4_5 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x1 x2) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op x0 (op (op x2 x0) (op (op x2 (op x0 x0)) (op x0 x0))))) (op x0 x0))))).trans ((s4_5 x0 x1 (op (op x2 x0) (op (op x2 (op x0 x0)) (op x0 x0)))) : (op x0 (op (op x1 x0) (op (op x1 (op x0 (op (op x2 x0) (op (op x2 (op x0 x0)) (op x0 x0))))) (op x0 x0)))) = x1))
    have s4_21 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s4_16 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0))))).trans ((s4_16 x0 x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) : (op x0 (op (op x1 x0) (op (op x1 (op (op x2 x1) (op (op x2 x0) (op x1 x1)))) (op x0 x0)))) = x1))
    have s4_23 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s4_21 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s4_30 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_23 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_23 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_30 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_30 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 (op x0 x2)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 (op x0 x2)) (op x0 x0)))) = x1)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x0 x2)) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op x1 (op x0 x2)) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x1 x1)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e36 x1 x0 x2).symm : (op (op x0 (op x1 x2)) (op x1 x1)) = (d1 x1 x0 x2))
  have e47 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x0)) = (op x1 (op x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x0))) (e37 x1 x0 x2).symm) : (i1 (d1 x0 x1 x2) (op x0 x0)) = (i1 (op (op x1 (op x0 x2)) (op x0 x0)) (op x0 x0))).trans ((e16 (op x1 (op x0 x2)) (op x0 x0)) : (i1 (op (op x1 (op x0 x2)) (op x0 x0)) (op x0 x0)) = (op x1 (op x0 x2))))
  have e48 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x2)) = (d1 x2 x0 (i2 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x2))) (e17 x2 x1).symm) : (op (op x0 x1) (op x2 x2)) = (op (op x0 (op x2 (i2 x1 x2))) (op x2 x2))).trans ((e37 x0 x2 (i2 x1 x2)) : (op (op x0 (op x2 (i2 x1 x2))) (op x2 x2)) = (d1 x2 x0 (i2 x1 x2))))
  have e111 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d1 x0 x1 x2))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (d1 x0 x1 h)))) (e18 x0 x2).symm) : (op x0 (op (op x1 x0) (d1 x0 x1 x2))) = (op x0 (op (op x1 x0) (d1 x0 x1 (i2 (op x0 x2) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e48 x1 (op x0 x2) x0).symm) : (op x0 (op (op x1 x0) (d1 x0 x1 (i2 (op x0 x2) x0)))) = (op x0 (op (op x1 x0) (op (op x1 (op x0 x2)) (op x0 x0)))))).trans ((e14 x0 x1 x2) : (op x0 (op (op x1 x0) (op (op x1 (op x0 x2)) (op x0 x0)))) = x1))
  have e112 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (d1 x0 (op x0 x3) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (d1 x0 h x2)), (e111 x0 h x2)⟩) (op (op (op x0 x3) x0) (d1 x0 (op x0 x3) x2)) x3 (e111 x0 (op x0 x3) x2)
  obtain ⟨d2, e113⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (d1 x1 x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (d1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e114 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x1 x0 x0)) = (d2 x0 x1) := fun x0 x1 => ((e113 x0 x1).symm : (op (op x0 x1) (d1 x1 x0 x0)) = (d2 x0 x1))
  have e116 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e113 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op x0 x1) x0) (d1 x0 (op x0 x1) (op x0 x1)))).trans ((e112 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (d1 x0 (op x0 x1) (op x0 x1))) = x1))
  have e119 : ∀ (x0 x1 x2 : M), (i1 x0 (op (op x0 x1) (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (op x0 x1) (d1 x1 x0 x2)))) (e111 x1 x0 x2).symm) : (i1 x0 (op (op x0 x1) (d1 x1 x0 x2))) = (i1 (op x1 (op (op x0 x1) (d1 x1 x0 x2))) (op (op x0 x1) (d1 x1 x0 x2)))).trans ((e16 x1 (op (op x0 x1) (d1 x1 x0 x2))) : (i1 (op x1 (op (op x0 x1) (d1 x1 x0 x2))) (op (op x0 x1) (d1 x1 x0 x2))) = x1))
  have e146 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x1))) (e15 x0 x1).symm) : (d2 x0 (i1 x0 x1)) = (d2 (op (i1 x0 x1) x1) (i1 x0 x1))).trans ((e116 (i1 x0 x1) x1) : (d2 (op (i1 x0 x1) x1) (i1 x0 x1)) = x1))
  have e186 : ∀ (x0 x2 x3 : M), (op (op x0 (i1 x0 x3)) (d1 (i1 x0 x3) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (op x0 h) (d1 h x0 x2)), (e119 x0 h x2)⟩) (op (op x0 (i1 x0 x3)) (d1 (i1 x0 x3) x0 x2)) x3 (e119 x0 (i1 x0 x3) x2)
  obtain ⟨d3, e187⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x0) (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op (op x1 x0) (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e188 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x1 x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e187 x1 x0).symm : (op (op x0 x1) (d1 x1 x0 x1)) = (d3 x1 x0))
  have e189 : ∀ (x0 x1 : M), (i1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e187 x1 x0)) : (i1 x0 (d3 x1 x0)) = (i1 x0 (op (op x0 x1) (d1 x1 x0 x1)))).trans ((e119 x0 x1 x1) : (i1 x0 (op (op x0 x1) (d1 x1 x0 x1))) = x1))
  have e190 : ∀ (x0 x1 : M), (d3 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e187 (i1 x0 x1) x0) : (d3 (i1 x0 x1) x0) = (op (op x0 (i1 x0 x1)) (d1 (i1 x0 x1) x0 (i1 x0 x1)))).trans ((e186 x0 (i1 x0 x1) x1) : (op (op x0 (i1 x0 x1)) (d1 (i1 x0 x1) x0 (i1 x0 x1))) = x1))
  have e202 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e189 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (i1 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e15 x1 (d3 x0 x1)) : (op (i1 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e203 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e189 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (i1 x0 (d3 x1 x0)))).trans ((e146 x0 (d3 x1 x0)) : (d2 x0 (i1 x0 (d3 x1 x0))) = (d3 x1 x0)))
  have e205 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e16 x0 x1).symm) : (d3 x0 (op x0 x1)) = (d3 (i1 (op x0 x1) x1) (op x0 x1))).trans ((e190 (op x0 x1) x1) : (d3 (i1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e239 : ∀ (x0 x1 : M), (d3 (op x0 x1) (d3 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 (op x0 x1) h)) (e203 x0 x1).symm) : (d3 (op x0 x1) (d3 x1 x0)) = (d3 (op x0 x1) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 (op x0 x1) h)) (e114 x0 x1).symm) : (d3 (op x0 x1) (d2 x0 x1)) = (d3 (op x0 x1) (op (op x0 x1) (d1 x1 x0 x0))))).trans ((e205 (op x0 x1) (d1 x1 x0 x0)) : (d3 (op x0 x1) (op (op x0 x1) (d1 x1 x0 x0))) = (d1 x1 x0 x0)))
  have e241 : ∀ (x0 x1 : M), (d3 (op x0 x1) (d3 x1 x0)) = (d1 x1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 x1) h)) (e188 x0 x1).symm) : (d3 (op x0 x1) (d3 x1 x0)) = (d3 (op x0 x1) (op (op x0 x1) (d1 x1 x0 x1)))).trans ((e205 (op x0 x1) (d1 x1 x0 x1)) : (d3 (op x0 x1) (op (op x0 x1) (d1 x1 x0 x1))) = (d1 x1 x0 x1)))
  have e270 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d1 x0 x1 x1) := fun x0 x1 => (((e241 x1 x0).symm : (d1 x0 x1 x0) = (d3 (op x1 x0) (d3 x0 x1))).trans ((e239 x1 x0) : (d3 (op x1 x0) (d3 x0 x1)) = (d1 x0 x1 x1)))
  have e273 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (op x0 (op x1 x1)) := fun x0 x1 => ((((e47 x1 x0 x0).symm : (op x0 (op x1 x0)) = (i1 (d1 x1 x0 x0) (op x1 x1))).trans ((congrArg (fun (h : M) => (i1 h (op x1 x1))) (e270 x1 x0).symm) : (i1 (d1 x1 x0 x0) (op x1 x1)) = (i1 (d1 x1 x0 x1) (op x1 x1)))).trans ((e47 x1 x0 x1) : (i1 (d1 x1 x0 x1) (op x1 x1)) = (op x0 (op x1 x1))))
  have e291 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e205 x1 (op x0 x0)).symm : (op x0 x0) = (d3 x1 (op x1 (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 x1 h)) (e273 x1 x0).symm) : (d3 x1 (op x1 (op x0 x0))) = (d3 x1 (op x1 (op x0 x1))))).trans ((e205 x1 (op x0 x1)) : (d3 x1 (op x1 (op x0 x1))) = (op x0 x1)))
  have e317 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e291 x0 (d3 x0 x1)) : (op x0 x0) = (op x0 (d3 x0 x1))).trans ((e202 x0 x1) : (op x0 (d3 x0 x1)) = x1))
  intro ua ub
  exact (e317 ua ua).symm.trans (e317 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 (op x1 x2)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

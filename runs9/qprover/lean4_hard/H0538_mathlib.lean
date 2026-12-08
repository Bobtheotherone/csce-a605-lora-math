import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0))))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op (op c900 (op c910 c900)) (op c900 (op c910 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h (op c900 (op c910 c910)))))) s2_4) : (op c910 (op c910 (op (op c900 (op c910 c900)) (op c900 (op c910 c910))))) = (op c910 (op c910 (op (op c901 (op c910 c901)) (op c900 (op c910 c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op c910 (op (op c901 (op c910 c901)) (op c900 (op c910 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 (op c910 c900)) (op c911 (op c910 c910))) = (op (op c901 (op c910 c901)) (op c911 (op c910 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
    have s4_8 : (op (op c900 (op c910 c900)) (op c911 (op c910 c910))) = (op (op c901 (op c910 c901)) (op c911 (op c910 c910))) := (hyp : (op (op c900 (op c910 c900)) (op c911 (op c910 c910))) = (op (op c901 (op c910 c901)) (op c911 (op c910 c910))))
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op x2 (op x0 x0))))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x2 (op x0 x0)))))) (s4_6 x1 x0).symm) : (op x0 (op x0 (op x1 (op x2 (op x0 x0))))) = (op x0 (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 (op x0 x0)))))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op x0 (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 (op x0 x0))))) = (i1 x1 x0)))
    have s4_17 : c900 = c901 := ((((((s4_7 c900 c910).symm : c900 = (i1 (op c900 (op c910 c900)) c910)).trans ((s4_11 c910 (op c900 (op c910 c900)) c911).symm : (i1 (op c900 (op c910 c900)) c910) = (op c910 (op c910 (op (op c900 (op c910 c900)) (op c911 (op c910 c910))))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s4_8) : (op c910 (op c910 (op (op c900 (op c910 c900)) (op c911 (op c910 c910))))) = (op c910 (op c910 (op (op c901 (op c910 c901)) (op c911 (op c910 c910))))))).trans ((s4_11 c910 (op c901 (op c910 c901)) c911) : (op c910 (op c910 (op (op c901 (op c910 c901)) (op c911 (op c910 c910))))) = (i1 (op c901 (op c910 c901)) c910))).trans ((s4_7 c901 c910) : (i1 (op c901 (op c910 c901)) c910) = c901))
    exact (s4_17 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) (op x1 (i2 x3 x1 x2))) (op x2 (op x1 x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) (op x2 (op x1 x1)))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) (op x2 (op x1 x1)))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) x1 x2) x0 (e4 x1 x2 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0))))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) x1 x2) = x0)
  have e13 : ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) (op x1 (i2 x3 x1 x2))) (op x2 (op x1 x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x1 x2)) (fun (h : M) => ⟨(op (op h (op x1 h)) (op x2 (op x1 x1))), (e10 h x1 x2)⟩) (op (op (i2 x3 x1 x2) (op x1 (i2 x3 x1 x2))) (op x2 (op x1 x1))) x3 (e10 (i2 x3 x1 x2) x1 x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 x0)) (op x2 (op x1 x1))), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (i2 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h x1 x2)) (e14 x0 x1 x2)) : (i2 (d1 x0 x1 x2) x1 x2) = (i2 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) x1 x2)).trans ((e10 x0 x1 x2) : (i2 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) x1 x2) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e14 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (i2 x0 x1 x2) (op x1 (i2 x0 x1 x2))) (op x2 (op x1 x1)))).trans ((e13 x1 x2 x0) : (op (op (i2 x0 x1 x2) (op x1 (i2 x0 x1 x2))) (op x2 (op x1 x1))) = x0))
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x2))) = (d1 (i1 x0 x2) x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x2 x2)))) (e7 x0 x2).symm) : (op x0 (op x1 (op x2 x2))) = (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (op x1 (op x2 x2)))).trans ((e15 (i1 x0 x2) x2 x1) : (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (op x1 (op x2 x2))) = (d1 (i1 x0 x2) x2 x1)))
  have e37 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x0 (d1 h x0 x2)))) (e8 x1 x0).symm) : (op x0 (op x0 (d1 x1 x0 x2))) = (op x0 (op x0 (d1 (i1 (op x1 (op x0 x1)) x0) x0 x2)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e25 (op x1 (op x0 x1)) x2 x0).symm) : (op x0 (op x0 (d1 (i1 (op x1 (op x0 x1)) x0) x0 x2))) = (op x0 (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0))))))).trans ((e6 x0 x1 x2) : (op x0 (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0))))) = x1))
  have e38 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x0 x3) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e37 x0 h x2)⟩) (op x0 (d1 (op x0 x3) x0 x2)) x3 (e37 x0 (op x0 x3) x2)
  obtain ⟨d2, e39⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e39 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (d1 x1 x0 x1)))).trans ((e37 x0 x1 x1) : (op x0 (op x0 (d1 x1 x0 x1))) = x1))
  have e42 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e39 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (d1 (op x0 x1) x0 (op x0 x1)))).trans ((e38 x0 (op x0 x1) x1) : (op x0 (d1 (op x0 x1) x0 (op x0 x1))) = x1))
  have e43 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x0 x1) x0 x2)) = x1 := fun x0 x1 x2 => ((e38 x0 x2 x1) : (op x0 (d1 (op x0 x1) x0 x2)) = x1)
  have e44 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d1 h x0 x2), (e37 x0 h x2)⟩) (d1 (op x0 (op x0 x3)) x0 x2) x3 (e37 x0 (op x0 (op x0 x3)) x2)
  have e45 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e44 x0 x2 x1) : (d1 (op x0 (op x0 x1)) x0 x2) = x1)
  have e47 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op x1 (op x1 x0)) := fun x0 x1 x2 => (((e37 x1 (i2 x0 x1 x2) x2).symm : (i2 x0 x1 x2) = (op x1 (op x1 (d1 (i2 x0 x1 x2) x1 x2)))).trans ((congrArg (fun (h : M) => (op x1 (op x1 h))) (e17 x0 x1 x2)) : (op x1 (op x1 (d1 (i2 x0 x1 x2) x1 x2))) = (op x1 (op x1 x0))))
  have e61 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x0 x2) = (d2 x1 x0) := fun x0 x1 x2 => (((e42 x0 (d1 (op x0 x1) x0 x2)).symm : (d1 (op x0 x1) x0 x2) = (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e43 x0 x1 x2)) : (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0) = (d2 x1 x0)))
  have e65 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0 x1) x1 x0) x0 x2) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e25 x0 x0 x1).symm) : (d1 (d1 (i1 x0 x1) x1 x0) x0 x2) = (d1 (op x0 (op x0 (op x1 x1))) x0 x2)).trans ((e45 x0 (op x1 x1) x2) : (d1 (op x0 (op x0 (op x1 x1))) x0 x2) = (op x1 x1)))
  have e67 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e37 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2)).trans ((e45 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e70 : ∀ (x0 x1 x2 x3 : M), (i2 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x1 x3)) (e67 x0 x1 x3 x2).symm) : (i2 (d1 x0 x1 x2) x1 x3) = (i2 (d1 x0 x1 x3) x1 x3)).trans ((e16 x0 x1 x3) : (i2 (d1 x0 x1 x3) x1 x3) = x0))
  have e84 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x1 x0) = (i2 (op x1 x1) x0 x2) := fun x0 x1 x2 => (((e25 x0 x0 x1).symm : (d1 (i1 x0 x1) x1 x0) = (op x0 (op x0 (op x1 x1)))).trans ((e47 (op x1 x1) x0 x2).symm : (op x0 (op x0 (op x1 x1))) = (i2 (op x1 x1) x0 x2)))
  have e86 : ∀ (x0 x1 x2 : M), (op x0 (i2 x1 x1 x2)) = (d1 (i1 x0 x1) x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e47 x1 x1 x2)) : (op x0 (i2 x1 x1 x2)) = (op x0 (op x1 (op x1 x1)))).trans ((e25 x0 x1 x1) : (op x0 (op x1 (op x1 x1))) = (d1 (i1 x0 x1) x1 x1)))
  have e119 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (i1 x0 x1) x1 x2) x0 x3) = (op x1 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0 x3)) (e67 (i1 x0 x1) x1 x0 x2).symm) : (d1 (d1 (i1 x0 x1) x1 x2) x0 x3) = (d1 (d1 (i1 x0 x1) x1 x0) x0 x3)).trans ((e65 x0 x1 x3) : (d1 (d1 (i1 x0 x1) x1 x0) x0 x3) = (op x1 x1)))
  have e129 : ∀ (x0 x1 x2 x3 : M), (i2 (i2 (op x0 x0) x1 x2) x0 x3) = (i1 x1 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i2 h x0 x3)) (e84 x1 x0 x2).symm) : (i2 (i2 (op x0 x0) x1 x2) x0 x3) = (i2 (d1 (i1 x1 x0) x0 x1) x0 x3)).trans ((e70 (i1 x1 x0) x0 x1 x3) : (i2 (d1 (i1 x1 x0) x0 x1) x0 x3) = (i1 x1 x0)))
  have e205 : ∀ (x0 x1 x2 : M), (d2 (i2 x0 x0 x1) x2) = (op x0 x0) := fun x0 x1 x2 => ((((e61 x2 (i2 x0 x0 x1) x0).symm : (d2 (i2 x0 x0 x1) x2) = (d1 (op x2 (i2 x0 x0 x1)) x2 x0)).trans ((congrArg (fun (h : M) => (d1 h x2 x0)) (e86 x2 x0 x1)) : (d1 (op x2 (i2 x0 x0 x1)) x2 x0) = (d1 (d1 (i1 x2 x0) x0 x0) x2 x0))).trans ((e119 x2 x0 x0 x0) : (d1 (d1 (i1 x2 x0) x0 x0) x2 x0) = (op x0 x0)))
  have e207 : ∀ (x0 x1 x2 : M), (i2 x0 x0 x1) = (op x2 (op x0 x0)) := fun x0 x1 x2 => (((e41 x2 (i2 x0 x0 x1)).symm : (i2 x0 x0 x1) = (op x2 (d2 (i2 x0 x0 x1) x2))).trans ((congrArg (fun (h : M) => (op x2 h)) (e205 x0 x1 x2)) : (op x2 (d2 (i2 x0 x0 x1) x2)) = (op x2 (op x0 x0))))
  have e223 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = (op x1 (op x0 x0)) := fun x0 x1 => (((e47 x0 x0 x0).symm : (op x0 (op x0 x0)) = (i2 x0 x0 x0)).trans ((e207 x0 x0 x1) : (i2 x0 x0 x0) = (op x1 (op x0 x0))))
  have e347 : ∀ (x0 x1 : M), (i1 x0 x1) = (i1 (op x1 x1) x1) := fun x0 x1 => ((((((e70 (i1 x0 x1) x1 x1 x0).symm : (i1 x0 x1) = (i2 (d1 (i1 x0 x1) x1 x1) x1 x0)).trans ((congrArg (fun (h : M) => (i2 h x1 x0)) (e25 x0 x1 x1).symm) : (i2 (d1 (i1 x0 x1) x1 x1) x1 x0) = (i2 (op x0 (op x1 (op x1 x1))) x1 x0))).trans ((congrArg (fun (h : M) => (i2 (op x0 h) x1 x0)) (e223 x1 (op x1 x1))) : (i2 (op x0 (op x1 (op x1 x1))) x1 x0) = (i2 (op x0 (op (op x1 x1) (op x1 x1))) x1 x0))).trans ((congrArg (fun (h : M) => (i2 h x1 x0)) (e207 (op x1 x1) x0 x0).symm) : (i2 (op x0 (op (op x1 x1) (op x1 x1))) x1 x0) = (i2 (i2 (op x1 x1) (op x1 x1) x0) x1 x0))).trans ((e129 x1 (op x1 x1) x0 x0) : (i2 (i2 (op x1 x1) (op x1 x1) x0) x1 x0) = (i1 (op x1 x1) x1)))
  have e351 : ∀ (x0 x1 : M), (i1 (op x0 x0) x0) = x1 := fun x0 x1 => (((e347 (op x1 (op x0 x1)) x0).symm : (i1 (op x0 x0) x0) = (i1 (op x1 (op x0 x1)) x0)).trans ((e8 x1 x0) : (i1 (op x1 (op x0 x1)) x0) = x1))
  intro ua ub
  exact (e351 ua ua).symm.trans (e351 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

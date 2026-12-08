import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op (op x1 x2) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op (op x1 x2) x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op c900 c910) (op (op c910 c900) c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op (op c910 c900) c910)))))) s2_4) : (op c910 (op c910 (op c910 (op (op c900 c910) (op (op c910 c900) c910))))) = (op c910 (op c910 (op c910 (op (op c901 c910) (op (op c910 c900) c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op c910 (op c910 (op (op c901 c910) (op (op c910 c900) c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) (op h x0)))))) (s4_5 x0 x2 x0).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 x0))))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x0 (op x0 (op (op x2 x0) (op (op x0 x0) x0))))) x0)))))).trans ((s4_5 x0 x1 (op x0 (op x0 (op (op x2 x0) (op (op x0 x0) x0))))) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x0 (op x0 (op (op x2 x0) (op (op x0 x0) x0))))) x0))))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) h))))) (s4_6 x2 x0).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))))).trans ((s4_14 x0 x1 (i1 x2 x0)) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))) = x1))
    have s4_23 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (s4_16 (op x2 x0) x1 x0).symm) : (op x0 (op x0 (op x0 x1))) = (op x0 (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))))))).trans ((s4_16 x0 x2 (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))) : (op x0 (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0))))))) = x2))
    exact (((s4_23 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s4_23 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0))))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_21 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) (op h x0)))))) (s6_10 x0 x2).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 x0))))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 (i2 x2 x0)) x0)))))).trans ((s6_7 x0 x1 (i2 x2 x0)) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 (i2 x2 x0)) x0))))) = x1))
    have s6_27 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) h))))) (s6_8 x2 x0).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) x2)))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))))).trans ((s6_21 x0 x1 (i1 x2 x0)) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))) = x1))
    have s6_35 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (s6_10 (op x2 x0) x1).symm) : (op x0 (op x0 (op x0 x1))) = (op x0 (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))))).trans ((s6_27 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))) = x2))
    exact (((s6_35 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s6_35 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x0 x1) x0) x1) x0 (e6 x1 (op (op x0 x1) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e13 : ∀ (x0 x1 : M), (op (op (i3 x0 x1) x1) (i3 x0 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (op (i3 x0 x1) x1) (i3 x0 x1)) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op x0 x1) x0) x1) = x0)
  have e25 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) (i2 x0 x1))) (e11 x1 x0).symm) : (i3 (op x0 x1) (i2 x0 x1)) = (i3 (op (op x1 (i2 x0 x1)) x1) (i2 x0 x1))).trans ((e14 x1 (i2 x0 x1)) : (i3 (op (op x1 (i2 x0 x1)) x1) (i2 x0 x1)) = x1))
  have e26 : ∀ (x0 x1 : M), (i3 x0 (i2 (i1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i2 (i1 x0 x1) x1))) (e9 x0 x1).symm) : (i3 x0 (i2 (i1 x0 x1) x1)) = (i3 (op (i1 x0 x1) x1) (i2 (i1 x0 x1) x1))).trans ((e25 (i1 x0 x1) x1) : (i3 (op (i1 x0 x1) x1) (i2 (i1 x0 x1) x1)) = x1))
  have e36 : ∀ (x0 x2 x3 : M), (op x0 (op x0 (op (op (op x0 x3) x0) (op (op x0 x2) x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op x0 (op (op h x0) (op (op x0 x2) x0)))), (e8 x0 h x2)⟩) (op x0 (op x0 (op (op (op x0 x3) x0) (op (op x0 x2) x0)))) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e37⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x1 (op (op x0 x1) (op (op x1 x0) x1)))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op x0 x1) (op (op x1 x0) x1)))), fun x0 x1 => rfl⟩
  have e39 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e37 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x1) x0)))))).trans ((e8 x0 x1 x1) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x1) x0))))) = x1))
  have e40 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e37 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op x0 (op (op (op x0 x1) x0) (op (op x0 (op x0 x1)) x0))))).trans ((e36 x0 (op x0 x1) x1) : (op x0 (op x0 (op (op (op x0 x1) x0) (op (op x0 (op x0 x1)) x0)))) = x1))
  have e41 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x0 x1) x0) (op (op x0 x2) x0)))) = x1 := fun x0 x1 x2 => ((e36 x0 x2 x1) : (op x0 (op x0 (op (op (op x0 x1) x0) (op (op x0 x2) x0)))) = x1)
  have e42 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op x0 (op x0 x3)) x0) (op (op x0 x2) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op x0 (op (op h x0) (op (op x0 x2) x0))), (e8 x0 h x2)⟩) (op x0 (op (op (op x0 (op x0 x3)) x0) (op (op x0 x2) x0))) x3 (e8 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d2, e43⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op x0 x1) (op (op x1 x0) x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op (op x1 x0) x1))), fun x0 x1 => rfl⟩
  have e45 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e43 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x1) x0)))))).trans ((e8 x0 x1 x1) : (op x0 (op x0 (op x0 (op (op x1 x0) (op (op x0 x1) x0))))) = x1))
  have e46 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e43 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op x0 (op (op (op x0 (op x0 x1)) x0) (op (op x0 (op x0 (op x0 x1))) x0)))).trans ((e42 x0 (op x0 (op x0 x1)) x1) : (op x0 (op (op (op x0 (op x0 x1)) x0) (op (op x0 (op x0 (op x0 x1))) x0))) = x1))
  have e48 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 (op x0 x3))) x0) (op (op x0 x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op x0 h)))) (fun (h : M) => ⟨(op (op h x0) (op (op x0 x2) x0)), (e8 x0 h x2)⟩) (op (op (op x0 (op x0 (op x0 x3))) x0) (op (op x0 x2) x0)) x3 (e8 x0 (op x0 (op x0 (op x0 x3))) x2)
  obtain ⟨d3, e49⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e52 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 => (((e49 (op x0 (op x0 (op x0 x1))) x0) : (d3 (op x0 (op x0 (op x0 x1))) x0) = (op (op (op x0 (op x0 (op x0 x1))) x0) (op (op x0 (op x0 (op x0 (op x0 x1)))) x0))).trans ((e48 x0 (op x0 (op x0 (op x0 x1))) x1) : (op (op (op x0 (op x0 (op x0 x1))) x0) (op (op x0 (op x0 (op x0 (op x0 x1)))) x0)) = x1))
  have e70 : ∀ (x0 x1 : M), (i2 x0 x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e39 x1 x0).symm) : (i2 x0 x1) = (i2 (op x1 (d1 x0 x1)) x1)).trans ((e12 x1 (d1 x0 x1)) : (i2 (op x1 (d1 x0 x1)) x1) = (d1 x0 x1)))
  obtain ⟨d4, e110⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e111 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d4 x1 x0) := fun x0 x1 => ((e110 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d4 x1 x0))
  have e112 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e110 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op x1 (op x1 (op x1 x0))) x1)).trans ((e52 x1 x0) : (d3 (op x1 (op x1 (op x1 x0))) x1) = x0))
  have e122 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h) x0)) (e45 x0 x1).symm) : (d3 (op x0 x1) x0) = (d3 (op x0 (op x0 (op x0 (d2 x1 x0)))) x0)).trans ((e52 x0 (d2 x1 x0)) : (d3 (op x0 (op x0 (op x0 (d2 x1 x0)))) x0) = (d2 x1 x0)))
  have e146 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d4 (d1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e39 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op x0 (d1 x1 x0))))).trans ((e111 x0 (d1 x1 x0)) : (op x0 (op x0 (op x0 (d1 x1 x0)))) = (d4 (d1 x1 x0) x0)))
  have e150 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e111 x1 x0).symm) : (d2 (d4 x0 x1) x1) = (d2 (op x1 (op x1 (op x1 x0))) x1)).trans ((e46 x1 (op x1 x0)) : (d2 (op x1 (op x1 (op x1 x0))) x1) = (op x1 x0)))
  have e154 : ∀ (x0 x1 : M), (op x0 (d4 x1 x0)) = (d4 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e111 x0 x1).symm) : (op x0 (d4 x1 x0)) = (op x0 (op x0 (op x0 (op x0 x1))))).trans ((e111 x0 (op x0 x1)) : (op x0 (op x0 (op x0 (op x0 x1)))) = (d4 (op x0 x1) x0)))
  have e210 : ∀ (x0 x1 : M), (i3 x0 (d1 (i1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 x0 h)) (e70 (i1 x0 x1) x1).symm) : (i3 x0 (d1 (i1 x0 x1) x1)) = (i3 x0 (i2 (i1 x0 x1) x1))).trans ((e26 x0 x1) : (i3 x0 (i2 (i1 x0 x1) x1)) = x1))
  have e357 : ∀ (x0 x1 x2 : M), (d4 (d1 (op (op (op x0 x1) x0) (op (op x0 x2) x0)) x0) x0) = x1 := fun x0 x1 x2 => (((e146 x0 (op (op (op x0 x1) x0) (op (op x0 x2) x0))).symm : (d4 (d1 (op (op (op x0 x1) x0) (op (op x0 x2) x0)) x0) x0) = (op x0 (op x0 (op (op (op x0 x1) x0) (op (op x0 x2) x0))))).trans ((e41 x0 x1 x2) : (op x0 (op x0 (op (op (op x0 x1) x0) (op (op x0 x2) x0)))) = x1))
  have e358 : ∀ (x0 x2 x3 : M), (d1 (op (op (op x0 (d4 x3 x0)) x0) (op (op x0 x2) x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 h x0)) (fun (h : M) => ⟨(d1 (op (op (op x0 h) x0) (op (op x0 x2) x0)) x0), (e357 x0 h x2)⟩) (d1 (op (op (op x0 (d4 x3 x0)) x0) (op (op x0 x2) x0)) x0) x3 (e357 x0 (d4 x3 x0) x2)
  obtain ⟨d5, e359⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (op (op (op x1 x0) x1) (op (op x1 x0) x1)) x1) := ⟨fun x0 x1 => (d1 (op (op (op x1 x0) x1) (op (op x1 x0) x1)) x1), fun x0 x1 => rfl⟩
  have e361 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e359 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (d1 (op (op (op x1 x0) x1) (op (op x1 x0) x1)) x1) x1)).trans ((e357 x1 x0 x0) : (d4 (d1 (op (op (op x1 x0) x1) (op (op x1 x0) x1)) x1) x1) = x0))
  have e362 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e359 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (d1 (op (op (op x1 (d4 x0 x1)) x1) (op (op x1 (d4 x0 x1)) x1)) x1)).trans ((e358 x1 (d4 x0 x1) x0) : (d1 (op (op (op x1 (d4 x0 x1)) x1) (op (op x1 (d4 x0 x1)) x1)) x1) = x0))
  obtain ⟨d6, e365⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op (op x1 x0) x1) (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e366 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) (op (op x0 x1) x0)) = (d6 x1 x0) := fun x0 x1 => ((e365 x1 x0).symm : (op (op (op x0 x1) x0) (op (op x0 x1) x0)) = (d6 x1 x0))
  have e367 : ∀ (x0 x1 : M), (d4 (d1 (d6 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (d1 h x1) x1)) (e365 x0 x1)) : (d4 (d1 (d6 x0 x1) x1) x1) = (d4 (d1 (op (op (op x1 x0) x1) (op (op x1 x0) x1)) x1) x1)).trans ((e357 x1 x0 x0) : (d4 (d1 (op (op (op x1 x0) x1) (op (op x1 x0) x1)) x1) x1) = x0))
  have e370 : ∀ (x0 x2 x3 : M), (op (op x0 (d4 (d1 (op x3 (op (op x0 x2) x0)) x0) x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 (d1 (op h (op (op x0 x2) x0)) x0) x0)) (fun (h : M) => ⟨(op (op x0 h) x0), (e357 x0 h x2)⟩) (op (op x0 (d4 (d1 (op x3 (op (op x0 x2) x0)) x0) x0)) x0) x3 (e357 x0 (d4 (d1 (op x3 (op (op x0 x2) x0)) x0) x0) x2)
  have e371 : ∀ (x0 x1 x2 : M), (op (d4 (op x0 (op (op x1 x2) x1)) x1) x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (d4 h x1) x1)) (e39 x1 (op x0 (op (op x1 x2) x1))).symm) : (op (d4 (op x0 (op (op x1 x2) x1)) x1) x1) = (op (d4 (op x1 (d1 (op x0 (op (op x1 x2) x1)) x1)) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e154 x1 (d1 (op x0 (op (op x1 x2) x1)) x1)).symm) : (op (d4 (op x1 (d1 (op x0 (op (op x1 x2) x1)) x1)) x1) x1) = (op (op x1 (d4 (d1 (op x0 (op (op x1 x2) x1)) x1) x1)) x1))).trans ((e370 x1 x2 x0) : (op (op x1 (d4 (d1 (op x0 (op (op x1 x2) x1)) x1) x1)) x1) = x0))
  have e399 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e361 x0 x1).symm) : (d3 x0 x1) = (d3 (d4 (d5 x0 x1) x1) x1)).trans ((e112 (d5 x0 x1) x1) : (d3 (d4 (d5 x0 x1) x1) x1) = (d5 x0 x1)))
  have e413 : ∀ (x0 x1 : M), (d2 x0 x1) = (d6 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e367 x0 x1).symm) : (d2 x0 x1) = (d2 (d4 (d1 (d6 x0 x1) x1) x1) x1)).trans ((e150 (d1 (d6 x0 x1) x1) x1) : (d2 (d4 (d1 (d6 x0 x1) x1) x1) x1) = (op x1 (d1 (d6 x0 x1) x1)))).trans ((e39 x1 (d6 x0 x1)) : (op x1 (d1 (d6 x0 x1) x1)) = (d6 x0 x1)))
  have e453 : ∀ (x0 x1 : M), (d5 (op x0 x1) x0) = (d6 x1 x0) := fun x0 x1 => ((((e399 (op x0 x1) x0).symm : (d5 (op x0 x1) x0) = (d3 (op x0 x1) x0)).trans ((e122 x0 x1) : (d3 (op x0 x1) x0) = (d2 x1 x0))).trans ((e413 x1 x0) : (d2 x1 x0) = (d6 x1 x0)))
  have e457 : ∀ (x0 x1 : M), (d6 (d1 x0 x1) x1) = (d5 x0 x1) := fun x0 x1 => (((e453 x1 (d1 x0 x1)).symm : (d6 (d1 x0 x1) x1) = (d5 (op x1 (d1 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e39 x1 x0)) : (d5 (op x1 (d1 x0 x1)) x1) = (d5 x0 x1)))
  have e477 : ∀ (x0 x1 : M), (op x0 x0) = (d6 x1 (i3 x0 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e13 x0 x1).symm) : (op x0 x0) = (op x0 (op (op (i3 x0 x1) x1) (i3 x0 x1)))).trans ((congrArg (fun (h : M) => (op h (op (op (i3 x0 x1) x1) (i3 x0 x1)))) (e13 x0 x1).symm) : (op x0 (op (op (i3 x0 x1) x1) (i3 x0 x1))) = (op (op (op (i3 x0 x1) x1) (i3 x0 x1)) (op (op (i3 x0 x1) x1) (i3 x0 x1))))).trans ((e366 (i3 x0 x1) x1) : (op (op (op (i3 x0 x1) x1) (i3 x0 x1)) (op (op (i3 x0 x1) x1) (i3 x0 x1))) = (d6 x1 (i3 x0 x1))))
  obtain ⟨d7, e525⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op x0 (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op x0 (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e526 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x1)) = (d7 x0 x1) := fun x0 x1 => ((e525 x0 x1).symm : (op x0 (op (op x1 x0) x1)) = (d7 x0 x1))
  have e527 : ∀ (x0 x1 : M), (op (d4 (d7 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 h x1) x1)) (e525 x0 x1)) : (op (d4 (d7 x0 x1) x1) x1) = (op (d4 (op x0 (op (op x1 x0) x1)) x1) x1)).trans ((e371 x0 x1 x0) : (op (d4 (op x0 (op (op x1 x0) x1)) x1) x1) = x0))
  have e560 : ∀ (x0 x1 : M), (d4 (d7 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e10 (d4 (d7 x0 x1) x1) x1).symm : (d4 (d7 x0 x1) x1) = (i1 (op (d4 (d7 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e527 x0 x1)) : (i1 (op (d4 (d7 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e585 : ∀ (x0 x1 : M), (d7 x0 (i3 x1 x0)) = (op x0 x1) := fun x0 x1 => (((e526 x0 (i3 x1 x0)).symm : (d7 x0 (i3 x1 x0)) = (op x0 (op (op (i3 x1 x0) x0) (i3 x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e13 x1 x0)) : (op x0 (op (op (i3 x1 x0) x0) (i3 x1 x0))) = (op x0 x1)))
  have e739 : ∀ (x0 x1 : M), (op x0 x0) = (d5 (i1 x0 x1) x1) := fun x0 x1 => ((((e477 x0 (d1 (i1 x0 x1) x1)) : (op x0 x0) = (d6 (d1 (i1 x0 x1) x1) (i3 x0 (d1 (i1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d6 (d1 (i1 x0 x1) x1) h)) (e210 x0 x1)) : (d6 (d1 (i1 x0 x1) x1) (i3 x0 (d1 (i1 x0 x1) x1))) = (d6 (d1 (i1 x0 x1) x1) x1))).trans ((e457 (i1 x0 x1) x1) : (d6 (d1 (i1 x0 x1) x1) x1) = (d5 (i1 x0 x1) x1)))
  have e772 : ∀ (x0 x1 : M), (d5 (i1 x0 x1) x1) = (d7 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e560 x0 x1).symm) : (d5 (i1 x0 x1) x1) = (d5 (d4 (d7 x0 x1) x1) x1)).trans ((e362 (d7 x0 x1) x1) : (d5 (d4 (d7 x0 x1) x1) x1) = (d7 x0 x1)))
  have e865 : ∀ (x0 x1 : M), (op x0 x0) = (d7 x0 x1) := fun x0 x1 => (((e739 x0 x1) : (op x0 x0) = (d5 (i1 x0 x1) x1)).trans ((e772 x0 x1) : (d5 (i1 x0 x1) x1) = (d7 x0 x1)))
  have e868 : ∀ (x0 x1 : M), (d1 (d7 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e865 x0 x1).symm) : (d1 (d7 x0 x1) x0) = (d1 (op x0 x0) x0)).trans ((e40 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e894 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e40 x1 x0).symm : x0 = (d1 (op x1 x0) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e585 x1 x0).symm) : (d1 (op x1 x0) x1) = (d1 (d7 x1 (i3 x0 x1)) x1))).trans ((e868 x1 (i3 x0 x1)) : (d1 (d7 x1 (i3 x0 x1)) x1) = x1))
  intro ua ub
  exact (e894 ua ua).symm.trans (e894 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op (op x1 x2) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

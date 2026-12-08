import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op x2 (op (op x1 x1) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op x2 (op (op x1 x1) x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op (op c900 c910) (op c900 (op (op c910 c910) c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h (op c900 (op (op c910 c910) c910)))))) s2_4) : (op c910 (op c910 (op (op c900 c910) (op c900 (op (op c910 c910) c910))))) = (op c910 (op c910 (op (op c901 c910) (op c900 (op (op c910 c910) c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op c910 (op (op c901 c910) (op c900 (op (op c910 c910) c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (s4_6 x2 (op (op x0 x0) x0)).symm) : (op x0 (op x0 (op (op x1 x0) x2))) = (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op (op x0 x0) x0)) (op (op x0 x0) x0)))))).trans ((s4_5 x0 x1 (i1 x2 (op (op x0 x0) x0))) : (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op (op x0 x0) x0)) (op (op x0 x0) x0))))) = x1))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s4_11 (op x2 x0) x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))))).trans ((s4_11 x0 x2 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) : (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0))))) = x2))
    exact (((s4_17 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s4_17 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_18 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (s6_8 x2 (op (op x0 x0) x0)).symm) : (op x0 (op x0 (op (op x1 x0) x2))) = (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op (op x0 x0) x0)) (op (op x0 x0) x0)))))).trans ((s6_7 x0 x1 (i1 x2 (op (op x0 x0) x0))) : (op x0 (op x0 (op (op x1 x0) (op (i1 x2 (op (op x0 x0) x0)) (op (op x0 x0) x0))))) = x1))
    have s6_26 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s6_10 (op x2 x0) x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))).trans ((s6_18 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))) = x2))
    exact (((s6_26 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s6_26 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M, ∀ (x1 : M), (op (op (i3 x1) (i3 x1)) (i3 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j6 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j6 a b h) x1)⟩
  have e7 : ∀ (x0 : M), (i3 (op (op x0 x0) x0)) = x0 := fun x0 => j6 (i3 (op (op x0 x0) x0)) x0 (e6 (op (op x0 x0) x0))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e20 : ∀ (x0 : M), (i3 (op (op x0 x0) x0)) = x0 := fun x0 => ((e7 x0) : (i3 (op (op x0 x0) x0)) = x0)
  have e35 : ∀ (x1 : M), (op (op (i3 x1) (i3 x1)) (i3 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i3 h)) (fun (h : M) => ⟨(op (op h h) h), (e20 h)⟩) (op (op (i3 x1) (i3 x1)) (i3 x1)) x1 (e20 (i3 x1))
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e37 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e36 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e38 : ∀ (x0 : M), (i3 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i3 h)) (e36 x0)) : (i3 (d1 x0)) = (i3 (op (op x0 x0) x0))).trans ((e20 x0) : (i3 (op (op x0 x0) x0)) = x0))
  have e39 : ∀ (x0 : M), (d1 (i3 x0)) = x0 := fun x0 => (((e36 (i3 x0)) : (d1 (i3 x0)) = (op (op (i3 x0) (i3 x0)) (i3 x0))).trans ((e35 x0) : (op (op (i3 x0) (i3 x0)) (i3 x0)) = x0))
  have e42 : ∀ (x0 : M), (i1 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e37 x0).symm) : (i1 (d1 x0) x0) = (i1 (op (op x0 x0) x0) x0)).trans ((e16 (op x0 x0) x0) : (i1 (op (op x0 x0) x0) x0) = (op x0 x0)))
  have e44 : ∀ (x0 : M), (op (i3 x0) (i3 x0)) = (i1 x0 (i3 x0)) := fun x0 => (((e42 (i3 x0)).symm : (op (i3 x0) (i3 x0)) = (i1 (d1 (i3 x0)) (i3 x0))).trans ((congrArg (fun (h : M) => (i1 h (i3 x0))) (e39 x0)) : (i1 (d1 (i3 x0)) (i3 x0)) = (i1 x0 (i3 x0))))
  obtain ⟨d2, e50⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 x0) (op x2 (d1 x0))) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op x2 (d1 x0))), fun x0 x1 x2 => rfl⟩
  have e51 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (d1 x1))) = (d2 x1 x0 x2) := fun x0 x1 x2 => ((e50 x1 x0 x2).symm : (op (op x0 x1) (op x2 (d1 x1))) = (d2 x1 x0 x2))
  have e64 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d1 x2))) = (d2 x2 (i1 x0 x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (d1 x2)))) (e15 x0 x2).symm) : (op x0 (op x1 (d1 x2))) = (op (op (i1 x0 x2) x2) (op x1 (d1 x2)))).trans ((e51 (i1 x0 x2) x2 x1) : (op (op (i1 x0 x2) x2) (op x1 (d1 x2))) = (d2 x2 (i1 x0 x2) x1)))
  have e65 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (i1 x2 (d1 x0))) = (op (op x1 x0) x2) := fun x0 x1 x2 => (((e51 x1 x0 (i1 x2 (d1 x0))).symm : (d2 x0 x1 (i1 x2 (d1 x0))) = (op (op x1 x0) (op (i1 x2 (d1 x0)) (d1 x0)))).trans ((congrArg (fun (h : M) => (op (op x1 x0) h)) (e15 x2 (d1 x0))) : (op (op x1 x0) (op (i1 x2 (d1 x0)) (d1 x0))) = (op (op x1 x0) x2)))
  have e68 : ∀ (x0 x1 x2 : M), (i2 (d2 x0 x1 x2) (op x1 x0)) = (op x2 (d1 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (op x1 x0))) (e51 x1 x0 x2).symm) : (i2 (d2 x0 x1 x2) (op x1 x0)) = (i2 (op (op x1 x0) (op x2 (d1 x0))) (op x1 x0))).trans ((e18 (op x1 x0) (op x2 (d1 x0))) : (i2 (op (op x1 x0) (op x2 (d1 x0))) (op x1 x0)) = (op x2 (d1 x0))))
  have e89 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 (i1 x1 (op x2 (d1 x0))) x0) x2) = x1 := fun x0 x1 x2 => (((e64 (i1 x1 (op x2 (d1 x0))) x2 x0).symm : (d2 x0 (i1 (i1 x1 (op x2 (d1 x0))) x0) x2) = (op (i1 x1 (op x2 (d1 x0))) (op x2 (d1 x0)))).trans ((e15 x1 (op x2 (d1 x0))) : (op (i1 x1 (op x2 (d1 x0))) (op x2 (d1 x0))) = x1))
  have e141 : ∀ (x0 x2 x3 : M), (i1 (i1 (d2 x0 x3 x2) (op x2 (d1 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h x2)) (fun (h : M) => ⟨(i1 (i1 h (op x2 (d1 x0))) x0), (e89 x0 h x2)⟩) (i1 (i1 (d2 x0 x3 x2) (op x2 (d1 x0))) x0) x3 (e89 x0 (d2 x0 x3 x2) x2)
  obtain ⟨d3, e142⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (i1 (i1 x0 (op x2 (d1 x1))) x1) := ⟨fun x0 x1 x2 => (i1 (i1 x0 (op x2 (d1 x1))) x1), fun x0 x1 x2 => rfl⟩
  have e144 : ∀ (x0 x1 x2 : M), (d2 x0 (d3 x1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h x2)) (e142 x1 x0 x2)) : (d2 x0 (d3 x1 x0 x2) x2) = (d2 x0 (i1 (i1 x1 (op x2 (d1 x0))) x0) x2)).trans ((e89 x0 x1 x2) : (d2 x0 (i1 (i1 x1 (op x2 (d1 x0))) x0) x2) = x1))
  have e145 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1 x2) x0 x2) = x1 := fun x0 x1 x2 => (((e142 (d2 x0 x1 x2) x0 x2) : (d3 (d2 x0 x1 x2) x0 x2) = (i1 (i1 (d2 x0 x1 x2) (op x2 (d1 x0))) x0)).trans ((e141 x0 x2 x1) : (i1 (i1 (d2 x0 x1 x2) (op x2 (d1 x0))) x0) = x1))
  have e150 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1 (i1 x2 (d1 x1))) x1) x2) = x0 := fun x0 x1 x2 => (((e65 x1 (d3 x0 x1 (i1 x2 (d1 x1))) x2).symm : (op (op (d3 x0 x1 (i1 x2 (d1 x1))) x1) x2) = (d2 x1 (d3 x0 x1 (i1 x2 (d1 x1))) (i1 x2 (d1 x1)))).trans ((e144 x1 x0 (i1 x2 (d1 x1))) : (d2 x1 (d3 x0 x1 (i1 x2 (d1 x1))) (i1 x2 (d1 x1))) = x0))
  have e188 : ∀ (x1 x2 x3 : M), (op (d3 (op x3 x2) x1 (i1 x2 (d1 x1))) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (d3 h x1 (i1 x2 (d1 x1))) x1), (e150 h x1 x2)⟩) (op (d3 (op x3 x2) x1 (i1 x2 (d1 x1))) x1) x3 (e150 (op x3 x2) x1 x2)
  obtain ⟨d4, e189⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d3 x0 x0 (i1 x1 (d1 x0))) x0) := ⟨fun x0 x1 => (op (d3 x0 x0 (i1 x1 (d1 x0))) x0), fun x0 x1 => rfl⟩
  have e191 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e189 x0 x1)) : (op (d4 x0 x1) x1) = (op (op (d3 x0 x0 (i1 x1 (d1 x0))) x0) x1)).trans ((e150 x0 x0 x1) : (op (op (d3 x0 x0 (i1 x1 (d1 x0))) x0) x1) = x0))
  have e192 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e189 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (op (d3 (op x0 x1) (op x0 x1) (i1 x1 (d1 (op x0 x1)))) (op x0 x1))).trans ((e188 (op x0 x1) x1 x0) : (op (d3 (op x0 x1) (op x0 x1) (i1 x1 (d1 (op x0 x1)))) (op x0 x1)) = x0))
  have e194 : ∀ (x1 x2 x3 : M), (d3 (op (op x3 x1) x2) x1 (i1 x2 (d1 x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x2)) (fun (h : M) => ⟨(d3 h x1 (i1 x2 (d1 x1))), (e150 h x1 x2)⟩) (d3 (op (op x3 x1) x2) x1 (i1 x2 (d1 x1))) x3 (e150 (op (op x3 x1) x2) x1 x2)
  obtain ⟨d5, e195⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (d3 x0 x1 (i1 x2 (d1 x1))) := ⟨fun x0 x1 x2 => (d3 x0 x1 (i1 x2 (d1 x1))), fun x0 x1 x2 => rfl⟩
  have e196 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (i1 x2 (d1 x1))) = (d5 x0 x1 x2) := fun x0 x1 x2 => ((e195 x0 x1 x2).symm : (d3 x0 x1 (i1 x2 (d1 x1))) = (d5 x0 x1 x2))
  have e197 : ∀ (x0 x1 x2 : M), (op (op (d5 x0 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x2)) (e195 x0 x1 x2)) : (op (op (d5 x0 x1 x2) x1) x2) = (op (op (d3 x0 x1 (i1 x2 (d1 x1))) x1) x2)).trans ((e150 x0 x1 x2) : (op (op (d3 x0 x1 (i1 x2 (d1 x1))) x1) x2) = x0))
  have e198 : ∀ (x0 x1 x2 : M), (d5 (op (op x0 x1) x2) x1 x2) = x0 := fun x0 x1 x2 => (((e195 (op (op x0 x1) x2) x1 x2) : (d5 (op (op x0 x1) x2) x1 x2) = (d3 (op (op x0 x1) x2) x1 (i1 x2 (d1 x1)))).trans ((e194 x1 x2 x0) : (d3 (op (op x0 x1) x2) x1 (i1 x2 (d1 x1))) = x0))
  have e219 : ∀ (x0 x1 : M), (i1 x0 x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e191 x0 x1).symm) : (i1 x0 x1) = (i1 (op (d4 x0 x1) x1) x1)).trans ((e16 (d4 x0 x1) x1) : (i1 (op (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e234 : ∀ (x0 x1 : M), (d4 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (i2 x0 x1))) (e17 x1 x0).symm) : (d4 x0 (i2 x0 x1)) = (d4 (op x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e192 x1 (i2 x0 x1)) : (d4 (op x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e244 : ∀ (x0 x1 x2 : M), (i2 x0 (op (d5 x0 x1 x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (op (d5 x0 x1 x2) x1))) (e197 x0 x1 x2).symm) : (i2 x0 (op (d5 x0 x1 x2) x1)) = (i2 (op (op (d5 x0 x1 x2) x1) x2) (op (d5 x0 x1 x2) x1))).trans ((e18 (op (d5 x0 x1 x2) x1) x2) : (i2 (op (op (d5 x0 x1 x2) x1) x2) (op (d5 x0 x1 x2) x1)) = x2))
  have e265 : ∀ (x0 : M), (d5 (d1 x0) x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d5 h x0 x0)) (e37 x0).symm) : (d5 (d1 x0) x0 x0) = (d5 (op (op x0 x0) x0) x0 x0)).trans ((e198 x0 x0 x0) : (d5 (op (op x0 x0) x0) x0 x0) = x0))
  have e320 : ∀ (x0 : M), (d5 x0 (i3 x0) (i3 x0)) = (i3 x0) := fun x0 => (((congrArg (fun (h : M) => (d5 h (i3 x0) (i3 x0))) (e39 x0).symm) : (d5 x0 (i3 x0) (i3 x0)) = (d5 (d1 (i3 x0)) (i3 x0) (i3 x0))).trans ((e265 (i3 x0)) : (d5 (d1 (i3 x0)) (i3 x0) (i3 x0)) = (i3 x0)))
  have e369 : ∀ (x0 x1 x3 : M), (op (d5 x0 x1 (i2 x0 x3)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(op (d5 x0 x1 h) x1), (e244 x0 x1 h)⟩) (op (d5 x0 x1 (i2 x0 x3)) x1) x3 (e244 x0 x1 (i2 x0 x3))
  obtain ⟨d6, e370⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (d5 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (d5 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e372 : ∀ (x0 x1 : M), (i2 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e370 x1 x0)) : (i2 x0 (d6 x1 x0)) = (i2 x0 (op (d5 x0 x1 x1) x1))).trans ((e244 x0 x1 x1) : (i2 x0 (op (d5 x0 x1 x1) x1)) = x1))
  have e373 : ∀ (x0 x1 : M), (d6 (i2 x0 x1) x0) = x1 := fun x0 x1 => (((e370 (i2 x0 x1) x0) : (d6 (i2 x0 x1) x0) = (op (d5 x0 (i2 x0 x1) (i2 x0 x1)) (i2 x0 x1))).trans ((e369 x0 (i2 x0 x1) x1) : (op (d5 x0 (i2 x0 x1) (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e376 : ∀ (x0 x1 : M), (op (d6 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d6 x0 x1) h)) (e372 x1 x0).symm) : (op (d6 x0 x1) x0) = (op (d6 x0 x1) (i2 x1 (d6 x0 x1)))).trans ((e17 (d6 x0 x1) x1) : (op (d6 x0 x1) (i2 x1 (d6 x0 x1))) = x1))
  have e377 : ∀ (x0 x1 : M), (d4 x0 x1) = (d6 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e372 x0 x1).symm) : (d4 x0 x1) = (d4 x0 (i2 x0 (d6 x1 x0)))).trans ((e234 x0 (d6 x1 x0)) : (d4 x0 (i2 x0 (d6 x1 x0))) = (d6 x1 x0)))
  have e382 : ∀ (x0 x1 x2 : M), (op (d5 x0 x1 x2) x1) = (d6 x2 x0) := fun x0 x1 x2 => (((e373 x0 (op (d5 x0 x1 x2) x1)).symm : (op (d5 x0 x1 x2) x1) = (d6 (i2 x0 (op (d5 x0 x1 x2) x1)) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e244 x0 x1 x2)) : (d6 (i2 x0 (op (d5 x0 x1 x2) x1)) x0) = (d6 x2 x0)))
  have e494 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (d6 (d1 x1) x2)) = (d5 x0 x1 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d3 x0 x1 h)) (e377 x2 (d1 x1)).symm) : (d3 x0 x1 (d6 (d1 x1) x2)) = (d3 x0 x1 (d4 x2 (d1 x1)))).trans ((congrArg (fun (h : M) => (d3 x0 x1 h)) (e219 x2 (d1 x1)).symm) : (d3 x0 x1 (d4 x2 (d1 x1))) = (d3 x0 x1 (i1 x2 (d1 x1))))).trans ((e196 x0 x1 x2) : (d3 x0 x1 (i1 x2 (d1 x1))) = (d5 x0 x1 x2)))
  have e497 : ∀ (x0 x1 x2 : M), (d5 (d2 x0 x1 (d6 (d1 x0) x2)) x0 x2) = x1 := fun x0 x1 x2 => (((e494 (d2 x0 x1 (d6 (d1 x0) x2)) x0 x2).symm : (d5 (d2 x0 x1 (d6 (d1 x0) x2)) x0 x2) = (d3 (d2 x0 x1 (d6 (d1 x0) x2)) x0 (d6 (d1 x0) x2))).trans ((e145 x0 x1 (d6 (d1 x0) x2)) : (d3 (d2 x0 x1 (d6 (d1 x0) x2)) x0 (d6 (d1 x0) x2)) = x1))
  have e523 : ∀ (x0 x2 x3 : M), (d2 x0 (d5 x3 x0 x2) (d6 (d1 x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d5 h x0 x2)) (fun (h : M) => ⟨(d2 x0 h (d6 (d1 x0) x2)), (e497 x0 h x2)⟩) (d2 x0 (d5 x3 x0 x2) (d6 (d1 x0) x2)) x3 (e497 x0 (d5 x3 x0 x2) x2)
  obtain ⟨d7, e524⟩ : ∃ d7 : M → M → M → M, ∀ (x0 x1 x2 : M), (d7 x0 x1 x2) = (d2 x1 x0 (d6 (d1 x1) x2)) := ⟨fun x0 x1 x2 => (d2 x1 x0 (d6 (d1 x1) x2)), fun x0 x1 x2 => rfl⟩
  have e525 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (d6 (d1 x0) x2)) = (d7 x1 x0 x2) := fun x0 x1 x2 => ((e524 x1 x0 x2).symm : (d2 x0 x1 (d6 (d1 x0) x2)) = (d7 x1 x0 x2))
  have e526 : ∀ (x0 x1 x2 : M), (d5 (d7 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x1 x2)) (e524 x0 x1 x2)) : (d5 (d7 x0 x1 x2) x1 x2) = (d5 (d2 x1 x0 (d6 (d1 x1) x2)) x1 x2)).trans ((e497 x1 x0 x2) : (d5 (d2 x1 x0 (d6 (d1 x1) x2)) x1 x2) = x0))
  have e527 : ∀ (x0 x1 x2 : M), (d7 (d5 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e524 (d5 x0 x1 x2) x1 x2) : (d7 (d5 x0 x1 x2) x1 x2) = (d2 x1 (d5 x0 x1 x2) (d6 (d1 x1) x2))).trans ((e523 x1 x2 x0) : (d2 x1 (d5 x0 x1 x2) (d6 (d1 x1) x2)) = x0))
  have e532 : ∀ (x0 x1 x2 : M), (d6 x0 (d7 x1 x2 x0)) = (op x1 x2) := fun x0 x1 x2 => (((e382 (d7 x1 x2 x0) x2 x0).symm : (d6 x0 (d7 x1 x2 x0)) = (op (d5 (d7 x1 x2 x0) x2 x0) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e526 x1 x2 x0)) : (op (d5 (d7 x1 x2 x0) x2 x0) x2) = (op x1 x2)))
  have e536 : ∀ (x0 : M), (d7 (i3 x0) (i3 x0) (i3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d7 h (i3 x0) (i3 x0))) (e320 x0).symm) : (d7 (i3 x0) (i3 x0) (i3 x0)) = (d7 (d5 x0 (i3 x0) (i3 x0)) (i3 x0) (i3 x0))).trans ((e527 x0 (i3 x0) (i3 x0)) : (d7 (d5 x0 (i3 x0) (i3 x0)) (i3 x0) (i3 x0)) = x0))
  have e544 : ∀ (x0 x1 x2 : M), (i2 (d7 x0 x1 x2) (op x0 x1)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i2 h (op x0 x1))) (e525 x1 x0 x2).symm) : (i2 (d7 x0 x1 x2) (op x0 x1)) = (i2 (d2 x1 x0 (d6 (d1 x1) x2)) (op x0 x1))).trans ((e68 x1 x0 (d6 (d1 x1) x2)) : (i2 (d2 x1 x0 (d6 (d1 x1) x2)) (op x0 x1)) = (op (d6 (d1 x1) x2) (d1 x1)))).trans ((e376 (d1 x1) x2) : (op (d6 (d1 x1) x2) (d1 x1)) = x2))
  have e548 : ∀ (x0 : M), (d7 x0 x0 x0) = (d1 x0) := fun x0 => (((((congrArg (fun (h : M) => (d7 x0 x0 h)) (e38 x0).symm) : (d7 x0 x0 x0) = (d7 x0 x0 (i3 (d1 x0)))).trans ((congrArg (fun (h : M) => (d7 x0 h (i3 (d1 x0)))) (e38 x0).symm) : (d7 x0 x0 (i3 (d1 x0))) = (d7 x0 (i3 (d1 x0)) (i3 (d1 x0))))).trans ((congrArg (fun (h : M) => (d7 h (i3 (d1 x0)) (i3 (d1 x0)))) (e38 x0).symm) : (d7 x0 (i3 (d1 x0)) (i3 (d1 x0))) = (d7 (i3 (d1 x0)) (i3 (d1 x0)) (i3 (d1 x0))))).trans ((e536 (d1 x0)) : (d7 (i3 (d1 x0)) (i3 (d1 x0)) (i3 (d1 x0))) = (d1 x0)))
  have e549 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d7 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e532 x2 x0 x1).symm) : (op (op x0 x1) x2) = (op (d6 x2 (d7 x0 x1 x2)) x2)).trans ((e376 x2 (d7 x0 x1 x2)) : (op (d6 x2 (d7 x0 x1 x2)) x2) = (d7 x0 x1 x2)))
  have e569 : ∀ (x0 x1 : M), (i2 (d7 (i3 x0) (i3 x0) x1) (d6 (i3 x0) x0)) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (i2 (d7 (i3 x0) (i3 x0) x1) h)) (e377 x0 (i3 x0)).symm) : (i2 (d7 (i3 x0) (i3 x0) x1) (d6 (i3 x0) x0)) = (i2 (d7 (i3 x0) (i3 x0) x1) (d4 x0 (i3 x0)))).trans ((congrArg (fun (h : M) => (i2 (d7 (i3 x0) (i3 x0) x1) h)) (e219 x0 (i3 x0)).symm) : (i2 (d7 (i3 x0) (i3 x0) x1) (d4 x0 (i3 x0))) = (i2 (d7 (i3 x0) (i3 x0) x1) (i1 x0 (i3 x0))))).trans ((congrArg (fun (h : M) => (i2 (d7 (i3 x0) (i3 x0) x1) h)) (e44 x0).symm) : (i2 (d7 (i3 x0) (i3 x0) x1) (i1 x0 (i3 x0))) = (i2 (d7 (i3 x0) (i3 x0) x1) (op (i3 x0) (i3 x0))))).trans ((e544 (i3 x0) (i3 x0) x1) : (i2 (d7 (i3 x0) (i3 x0) x1) (op (i3 x0) (i3 x0))) = x1))
  obtain ⟨d8, e593⟩ : ∃ d8 : M → M → M → M, ∀ (x0 x1 x2 : M), (d8 x0 x1 x2) = (d7 x0 x1 (op x2 (d1 x1))) := ⟨fun x0 x1 x2 => (d7 x0 x1 (op x2 (d1 x1))), fun x0 x1 x2 => rfl⟩
  have e594 : ∀ (x0 x1 x2 : M), (d7 x0 x1 (op x2 (d1 x1))) = (d8 x0 x1 x2) := fun x0 x1 x2 => ((e593 x0 x1 x2).symm : (d7 x0 x1 (op x2 (d1 x1))) = (d8 x0 x1 x2))
  have e982 : ∀ (x0 x1 : M), (i2 (d8 (i3 x0) (i3 x0) x1) (d6 (i3 x0) x0)) = (op x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (i2 h (d6 (i3 x0) x0))) (e594 (i3 x0) (i3 x0) x1).symm) : (i2 (d8 (i3 x0) (i3 x0) x1) (d6 (i3 x0) x0)) = (i2 (d7 (i3 x0) (i3 x0) (op x1 (d1 (i3 x0)))) (d6 (i3 x0) x0))).trans ((e569 x0 (op x1 (d1 (i3 x0)))) : (i2 (d7 (i3 x0) (i3 x0) (op x1 (d1 (i3 x0)))) (d6 (i3 x0) x0)) = (op x1 (d1 (i3 x0))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e39 x0)) : (op x1 (d1 (i3 x0))) = (op x1 x0)))
  have e4649 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d8 x1 x0 x2))) = x1 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (op x0 (op x0 h))) (e594 x1 x0 x2).symm) : (op x0 (op x0 (d8 x1 x0 x2))) = (op x0 (op x0 (d7 x1 x0 (op x2 (d1 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e549 x1 x0 (op x2 (d1 x0))).symm) : (op x0 (op x0 (d7 x1 x0 (op x2 (d1 x0))))) = (op x0 (op x0 (op (op x1 x0) (op x2 (d1 x0))))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op x2 h))))) (e548 x0).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 (d1 x0))))) = (op x0 (op x0 (op (op x1 x0) (op x2 (d7 x0 x0 x0))))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op x2 h))))) (e549 x0 x0 x0).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 (d7 x0 x0 x0))))) = (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))))).trans ((e14 x0 x1 x2) : (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x0) x0))))) = x1))
  have e4652 : ∀ (x0 x2 x3 : M), (d8 (op x0 (op x0 x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d8 h x0 x2), (e4649 x0 h x2)⟩) (d8 (op x0 (op x0 x3)) x0 x2) x3 (e4649 x0 (op x0 (op x0 x3)) x2)
  have e4653 : ∀ (x0 x1 x2 : M), (d8 (op x0 (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e4652 x0 x2 x1) : (d8 (op x0 (op x0 x1)) x0 x2) = x1)
  have e4872 : ∀ (x0 x1 x2 x3 : M), (d8 x0 x1 x2) = (d8 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d8 h x1 x2)) (e4649 x1 x0 x3).symm) : (d8 x0 x1 x2) = (d8 (op x1 (op x1 (d8 x0 x1 x3))) x1 x2)).trans ((e4653 x1 (d8 x0 x1 x3) x2) : (d8 (op x1 (op x1 (d8 x0 x1 x3))) x1 x2) = (d8 x0 x1 x3)))
  have e4896 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e982 x1 x0).symm : (op x0 x1) = (i2 (d8 (i3 x1) (i3 x1) x0) (d6 (i3 x1) x1))).trans ((congrArg (fun (h : M) => (i2 h (d6 (i3 x1) x1))) (e4872 (i3 x1) (i3 x1) x2 x0).symm) : (i2 (d8 (i3 x1) (i3 x1) x0) (d6 (i3 x1) x1)) = (i2 (d8 (i3 x1) (i3 x1) x2) (d6 (i3 x1) x1)))).trans ((e982 x1 x2) : (i2 (d8 (i3 x1) (i3 x1) x2) (d6 (i3 x1) x1)) = (op x2 x1)))
  have e4920 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e4896 (d6 x1 x2) x1 x0).symm : (op x0 x1) = (op (d6 x1 x2) x1)).trans ((e376 x1 x2) : (op (d6 x1 x2) x1) = x2))
  intro ua ub
  exact (e4920 ua ua ua).symm.trans (e4920 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op x2 (op (op x1 x1) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

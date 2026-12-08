import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op (op x1 x0) x2) x1) (op (op x0 x0) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op (op x1 x0) x2) x1) (op (op x0 x0) (op x0 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x1 x1) (op x1 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x1 x1) (op x1 x0)))) = x1)
    have s2_4 : (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)) := (hyp : (op (op c900 c900) (op c900 c910)) = (op (op c901 c901) (op c901 c910)))
    have s2_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (op (op x2 x2) (op x2 x0))))) (s2_3 (op x0 x2) x1 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = (op x0 (op (op (op (op x0 x2) (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (op (op x1 x1) (op x1 (op x0 x2))))) x0) (op (op x2 x2) (op x2 x0))))).trans ((s2_3 x0 x2 (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (op (op x1 x1) (op x1 (op x0 x2))))) : (op x0 (op (op (op (op x0 x2) (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (op (op x1 x1) (op x1 (op x0 x2))))) x0) (op (op x2 x2) (op x2 x0)))) = x2))
    have s2_11 : c900 = c901 := ((((s2_9 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c900 c900) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c900 c910) h))) s2_4) : (op c910 (op (op c900 c910) (op (op c900 c900) (op c900 c910)))) = (op c910 (op (op c900 c910) (op (op c901 c901) (op c901 c910)))))).trans ((s2_9 c910 c900 c901) : (op c910 (op (op c900 c910) (op (op c901 c901) (op c901 c910)))) = c901))
    exact (s2_11 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (i1 x2 x1)) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x1 x1) (op x1 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x1 x1) (op x1 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (op (i1 x0 x1) x1)) = x0)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (op (op x2 x2) (op x2 x0))))) (s4_5 (op x0 x2) x1 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x2) (op x2 x0)))) = (op x0 (op (op (op (op x0 x2) (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (op (op x1 x1) (op x1 (op x0 x2))))) x0) (op (op x2 x2) (op x2 x0))))).trans ((s4_5 x0 x2 (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (op (op x1 x1) (op x1 (op x0 x2))))) : (op x0 (op (op (op (op x0 x2) (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (op (op x1 x1) (op x1 (op x0 x2))))) x0) (op (op x2 x2) (op x2 x0)))) = x2))
    have s4_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) (i1 x2 x0)) (op (i1 x2 x0) x0))))).trans ((s4_17 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) (i1 x2 x0)) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
    have s4_27 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_22 c910 c900 c900).symm : (i1 c900 c910) = (op c910 (op (op c900 c910) c900))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_8) : (op c910 (op (op c900 c910) c900)) = (op c910 (op (op c901 c910) c901)))).trans ((s4_22 c910 c901 c901) : (op c910 (op (op c901 c910) c901)) = (i1 c901 c910)))
    have s4_33 : c900 = c901 := ((((((s4_6 c900 c910).symm : c900 = (op (op (i1 c900 c910) (i1 c900 c910)) (op (i1 c900 c910) c910))).trans ((congrArg (fun (h : M) => (op (op h (i1 c900 c910)) (op (i1 c900 c910) c910))) s4_27) : (op (op (i1 c900 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) h) (op (i1 c900 c910) c910))) s4_27) : (op (op (i1 c901 c910) (i1 c900 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) (i1 c901 c910)) (op h c910))) s4_27) : (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c901 c910) c910)))).trans ((s4_6 c901 c910) : (op (op (i1 c901 c910) (i1 c901 c910)) (op (i1 c901 c910) c910)) = c901))
    exact (s4_33 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x1 x1) (op x1 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x1 x1) (op x1 x0)))) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d1 x0 x1) := fun x0 x1 => ((e13 x0 x1).symm : (op (op x0 x0) (op x0 x1)) = (d1 x0 x1))
  have e35 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x1) x2) x0) (d1 x1 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op (op x0 x1) x2) x0) h))) (e14 x1 x0).symm) : (op x0 (op (op (op (op x0 x1) x2) x0) (d1 x1 x0))) = (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x1 x1) (op x1 x0))))).trans ((e6 x0 x1 x2) : (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x1 x1) (op x1 x0)))) = x1))
  have e36 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op x0 x3)) x2) x0) (d1 (op x0 x3) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op (op x0 h) x2) x0) (d1 h x0)), (e35 x0 h x2)⟩) (op (op (op (op x0 (op x0 x3)) x2) x0) (d1 (op x0 x3) x0)) x3 (e35 x0 (op x0 x3) x2)
  obtain ⟨d2, e37⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x0) x1) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) x1) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e39 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e37 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op (op (op x0 x1) x1) x0) (d1 x1 x0)))).trans ((e35 x0 x1 x1) : (op x0 (op (op (op (op x0 x1) x1) x0) (d1 x1 x0))) = x1))
  have e40 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e37 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op (op x0 (op x0 x1)) (op x0 x1)) x0) (d1 (op x0 x1) x0))).trans ((e36 x0 (op x0 x1) x1) : (op (op (op (op x0 (op x0 x1)) (op x0 x1)) x0) (d1 (op x0 x1) x0)) = x1))
  have e53 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d1 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (d1 x2 x0)))) (e35 (op x0 x2) x1 x0).symm) : (op x0 (op (op x1 x0) (d1 x2 x0))) = (op x0 (op (op (op (op x0 x2) (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (d1 x1 (op x0 x2)))) x0) (d1 x2 x0)))).trans ((e35 x0 x2 (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (d1 x1 (op x0 x2)))) : (op x0 (op (op (op (op x0 x2) (op (op (op (op (op x0 x2) x1) x0) (op x0 x2)) (d1 x1 (op x0 x2)))) x0) (d1 x2 x0))) = x2))
  have e57 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e39 x0 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op x0 (d2 x1 x0)))).trans ((e14 x0 (d2 x1 x0)) : (op (op x0 x0) (op x0 (d2 x1 x0))) = (d1 x0 (d2 x1 x0))))
  have e86 : ∀ (x0 x1 x3 : M), (op (op x1 x0) (d1 (op x0 x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x1 x0) (d1 h x0)), (e53 x0 x1 h)⟩) (op (op x1 x0) (d1 (op x0 x3) x0)) x3 (e53 x0 x1 (op x0 x3))
  have e87 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 (op x1 x2) x1)) = x2 := fun x0 x1 x2 => ((e86 x1 x0 x2) : (op (op x0 x1) (d1 (op x1 x2) x1)) = x2)
  have e106 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = (i2 x1 x0) := fun x0 x1 => (((e10 (d1 (op x0 x1) x0) x0).symm : (d1 (op x0 x1) x0) = (i2 (op (op (d1 (op x0 x1) x0) x0) (d1 (op x0 x1) x0)) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e87 (d1 (op x0 x1) x0) x0 x1)) : (i2 (op (op (d1 (op x0 x1) x0) x0) (d1 (op x0 x1) x0)) x0) = (i2 x1 x0)))
  have e184 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i2 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e106 x1 x2).symm) : (op (op x0 x1) (i2 x2 x1)) = (op (op x0 x1) (d1 (op x1 x2) x1))).trans ((e87 x0 x1 x2) : (op (op x0 x1) (d1 (op x1 x2) x1)) = x2))
  have e194 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x2)) = (i2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x2))) (e184 x1 x2 x0).symm) : (d2 x0 (op x1 x2)) = (d2 (op (op x1 x2) (i2 x0 x2)) (op x1 x2))).trans ((e40 (op x1 x2) (i2 x0 x2)) : (d2 (op (op x1 x2) (i2 x0 x2)) (op x1 x2)) = (i2 x0 x2)))
  have e202 : ∀ (x0 x1 : M), (d1 x0 (d2 (i2 x1 x0) x0)) = x1 := fun x0 x1 => (((e57 x0 (i2 x1 x0)).symm : (d1 x0 (d2 (i2 x1 x0) x0)) = (op (op x0 x0) (i2 x1 x0))).trans ((e184 x0 x0 x1) : (op (op x0 x0) (i2 x1 x0)) = x1))
  have e237 : ∀ (x0 x1 x2 : M), (i2 x0 (i2 x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((e194 x0 (op x0 x2) (i2 x1 x2)).symm : (i2 x0 (i2 x1 x2)) = (d2 x0 (op (op x0 x2) (i2 x1 x2)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e184 x0 x2 x1)) : (d2 x0 (op (op x0 x2) (i2 x1 x2))) = (d2 x0 x1)))
  have e239 : ∀ (x0 x2 : M), (d2 (i2 (d1 x0 x2) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d2 (i2 h x0) x0), (e202 x0 h)⟩) (d2 (i2 (d1 x0 x2) x0) x0) x2 (e202 x0 (d1 x0 x2))
  have e240 : ∀ (x0 x1 : M), (d2 (i2 (d1 x0 x1) x0) x0) = x1 := fun x0 x1 => ((e239 x0 x1) : (d2 (i2 (d1 x0 x1) x0) x0) = x1)
  have e258 : ∀ (x0 x1 : M), (i2 (i2 (i2 x0 x1) (op x1 x0)) x0) = x1 := fun x0 x1 => ((((e194 (i2 (i2 x0 x1) (op x1 x0)) x1 x0).symm : (i2 (i2 (i2 x0 x1) (op x1 x0)) x0) = (d2 (i2 (i2 x0 x1) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d2 (i2 h (op x1 x0)) (op x1 x0))) (e106 x1 x0).symm) : (d2 (i2 (i2 x0 x1) (op x1 x0)) (op x1 x0)) = (d2 (i2 (d1 (op x1 x0) x1) (op x1 x0)) (op x1 x0)))).trans ((e240 (op x1 x0) x1) : (d2 (i2 (d1 (op x1 x0) x1) (op x1 x0)) (op x1 x0)) = x1))
  have e654 : ∀ (x0 x2 : M), (i2 (i2 x0 (i2 x2 x0)) (op (i2 x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 h x0)) (fun (h : M) => ⟨(i2 (i2 x0 h) (op h x0)), (e258 x0 h)⟩) (i2 (i2 x0 (i2 x2 x0)) (op (i2 x2 x0) x0)) x2 (e258 x0 (i2 x2 x0))
  have e655 : ∀ (x0 x1 : M), (i2 (d2 x0 x1) (op (i2 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op (i2 x1 x0) x0))) (e237 x0 x1 x0).symm) : (i2 (d2 x0 x1) (op (i2 x1 x0) x0)) = (i2 (i2 x0 (i2 x1 x0)) (op (i2 x1 x0) x0))).trans ((e654 x0 x1) : (i2 (i2 x0 (i2 x1 x0)) (op (i2 x1 x0) x0)) = x1))
  have e683 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 x2)) = (i2 x0 x2) := fun x0 x1 x2 => (((e237 x0 (d2 x1 x2) (op (i2 x2 x1) x1)).symm : (d2 x0 (d2 x1 x2)) = (i2 x0 (i2 (d2 x1 x2) (op (i2 x2 x1) x1)))).trans ((congrArg (fun (h : M) => (i2 x0 h)) (e655 x1 x2)) : (i2 x0 (i2 (d2 x1 x2) (op (i2 x2 x1) x1))) = (i2 x0 x2)))
  have e698 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (i2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e40 x2 x1).symm) : (d2 x0 x1) = (d2 x0 (d2 (op x2 x1) x2))).trans ((e683 x0 (op x2 x1) x2) : (d2 x0 (d2 (op x2 x1) x2)) = (i2 x0 x2)))
  have e731 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) x2) = x1 := fun x0 x1 x2 => (((e698 (d2 x0 x1) x2 (op (i2 x1 x0) x0)) : (d2 (d2 x0 x1) x2) = (i2 (d2 x0 x1) (op (i2 x1 x0) x0))).trans ((e655 x0 x1) : (i2 (d2 x0 x1) (op (i2 x1 x0) x0)) = x1))
  have e785 : ∀ (x0 x2 x3 : M), (d2 x0 (d2 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(d2 x0 h), (e731 x0 h x2)⟩) (d2 x0 (d2 x3 x2)) x3 (e731 x0 (d2 x3 x2) x2)
  have e786 : ∀ (x0 x1 x2 : M), (i2 x0 x1) = x2 := fun x0 x1 x2 => (((e683 x0 x2 x1).symm : (i2 x0 x1) = (d2 x0 (d2 x2 x1))).trans ((e785 x0 x1 x2) : (d2 x0 (d2 x2 x1)) = x2))
  intro ua ub
  exact (e786 ua ua ua).symm.trans (e786 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op (op x1 x0) x2) x1) (op (op x0 x0) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

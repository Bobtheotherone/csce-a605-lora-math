import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x1 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x1 x2) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x2) x0) x0))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c900)) (op (op (op c910 c900) c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op (op c910 c900) c910) c910)))) s2_4) : (op c910 (op (op c900 (op c910 c900)) (op (op (op c910 c900) c910) c910))) = (op c910 (op (op c901 (op c910 c901)) (op (op (op c910 c900) c910) c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op c910 c901)) (op (op (op c910 c900) c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x2) x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x2) x0) x0))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e13 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x0 (op x0 x3))) (op (op (op x0 x2) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 h)) (op (op (op x0 x2) x0) x0)), (e6 x0 h x2)⟩) (op (op (op x0 x3) (op x0 (op x0 x3))) (op (op (op x0 x2) x0) x0)) x3 (e6 x0 (op x0 x3) x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) (op (op (op x1 x0) x1) x1)) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op (op (op x1 x0) x1) x1)), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e14 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x1) x0) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x1) x0) x0))) = x1))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e14 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op (op x0 (op x0 x1)) x0) x0))).trans ((e13 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op (op x0 (op x0 x1)) x0) x0)) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op (op x0 x2) x0) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op (op x0 x2) x0) x0)))) (e7 x1 x0).symm) : (op x0 (op x1 (op (op (op x0 x2) x0) x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op (op (op x0 x2) x0) x0)))).trans ((e6 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op (op (op x0 x2) x0) x0))) = (i1 x1 x0)))
  have e28 : ∀ (x0 x1 : M), (i1 (op (d1 x0 x1) x0) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (d1 x0 x1) h) x1)) (e16 x1 x0).symm) : (i1 (op (d1 x0 x1) x0) x1) = (i1 (op (d1 x0 x1) (op x1 (d1 x0 x1))) x1)).trans ((e8 (d1 x0 x1) x1) : (i1 (op (d1 x0 x1) (op x1 (d1 x0 x1))) x1) = (d1 x0 x1)))
  have e58 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x0) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op (op h x0) x0)))) (e16 x0 x2).symm) : (op x0 (op x1 (op (op x2 x0) x0))) = (op x0 (op x1 (op (op (op x0 (d1 x2 x0)) x0) x0)))).trans ((e22 x0 x1 (d1 x2 x0)) : (op x0 (op x1 (op (op (op x0 (d1 x2 x0)) x0) x0))) = (i1 x1 x0)))
  have e70 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x2 (op x0 (d1 x0 x1)))) = (i1 x2 (d1 x0 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) (op x2 (op h (d1 x0 x1))))) (e16 x1 x0).symm) : (op (d1 x0 x1) (op x2 (op x0 (d1 x0 x1)))) = (op (d1 x0 x1) (op x2 (op (op x1 (d1 x0 x1)) (d1 x0 x1))))).trans ((e58 (d1 x0 x1) x2 x1) : (op (d1 x0 x1) (op x2 (op (op x1 (d1 x0 x1)) (d1 x0 x1)))) = (i1 x2 (d1 x0 x1))))
  have e71 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d1 (i1 x0 x2) x2) := fun x0 x1 x2 => (((e17 x2 (op x0 (op (op x1 x2) x2))).symm : (op x0 (op (op x1 x2) x2)) = (d1 (op x2 (op x0 (op (op x1 x2) x2))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e58 x2 x0 x1)) : (d1 (op x2 (op x0 (op (op x1 x2) x2))) x2) = (d1 (i1 x0 x2) x2)))
  have e604 : ∀ (x0 x1 : M), (op (d1 x0 x0) (op x1 x0)) = (i1 x1 (d1 x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 x0) (op x1 h))) (e16 x0 x0).symm) : (op (d1 x0 x0) (op x1 x0)) = (op (d1 x0 x0) (op x1 (op x0 (d1 x0 x0))))).trans ((e70 x0 x0 x1) : (op (d1 x0 x0) (op x1 (op x0 (d1 x0 x0)))) = (i1 x1 (d1 x0 x0))))
  have e651 : ∀ (x0 x1 : M), (d1 (i1 x0 (d1 x1 x1)) (d1 x1 x1)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x1))) (e604 x1 x0).symm) : (d1 (i1 x0 (d1 x1 x1)) (d1 x1 x1)) = (d1 (op (d1 x1 x1) (op x0 x1)) (d1 x1 x1))).trans ((e17 (d1 x1 x1) (op x0 x1)) : (d1 (op (d1 x1 x1) (op x0 x1)) (d1 x1 x1)) = (op x0 x1)))
  have e653 : ∀ (x0 x1 : M), (d1 (i1 (d1 x0 x0) x0) x0) = (i1 (op x1 x0) (d1 x0 x0)) := fun x0 x1 => (((e71 (d1 x0 x0) x1 x0).symm : (d1 (i1 (d1 x0 x0) x0) x0) = (op (d1 x0 x0) (op (op x1 x0) x0))).trans ((e604 x0 (op x1 x0)) : (op (d1 x0 x0) (op (op x1 x0) x0)) = (i1 (op x1 x0) (d1 x0 x0))))
  have e700 : ∀ (x0 : M), (d1 (i1 (d1 x0 x0) x0) x0) = (d1 x0 (d1 x0 x0)) := fun x0 => (((e653 x0 (d1 x0 (d1 x0 x0))) : (d1 (i1 (d1 x0 x0) x0) x0) = (i1 (op (d1 x0 (d1 x0 x0)) x0) (d1 x0 x0))).trans ((e28 x0 (d1 x0 x0)) : (i1 (op (d1 x0 (d1 x0 x0)) x0) (d1 x0 x0)) = (d1 x0 (d1 x0 x0))))
  have e759 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d1 x1 x1)) = (d1 x1 (d1 x1 x1)) := fun x0 x1 => (((e653 x1 x0).symm : (i1 (op x0 x1) (d1 x1 x1)) = (d1 (i1 (d1 x1 x1) x1) x1)).trans ((e700 x1) : (d1 (i1 (d1 x1 x1) x1) x1) = (d1 x1 (d1 x1 x1))))
  have e761 : ∀ (x0 x1 : M), (op x0 x1) = (op (d1 x1 (d1 x1 x1)) x1) := fun x0 x1 => (((((e7 (op x0 x1) (d1 x1 x1)).symm : (op x0 x1) = (op (i1 (op x0 x1) (d1 x1 x1)) (op (d1 x1 x1) (i1 (op x0 x1) (d1 x1 x1))))).trans ((congrArg (fun (h : M) => (op h (op (d1 x1 x1) (i1 (op x0 x1) (d1 x1 x1))))) (e759 x0 x1)) : (op (i1 (op x0 x1) (d1 x1 x1)) (op (d1 x1 x1) (i1 (op x0 x1) (d1 x1 x1)))) = (op (d1 x1 (d1 x1 x1)) (op (d1 x1 x1) (i1 (op x0 x1) (d1 x1 x1)))))).trans ((congrArg (fun (h : M) => (op (d1 x1 (d1 x1 x1)) (op (d1 x1 x1) h))) (e759 x0 x1)) : (op (d1 x1 (d1 x1 x1)) (op (d1 x1 x1) (i1 (op x0 x1) (d1 x1 x1)))) = (op (d1 x1 (d1 x1 x1)) (op (d1 x1 x1) (d1 x1 (d1 x1 x1)))))).trans ((congrArg (fun (h : M) => (op (d1 x1 (d1 x1 x1)) h)) (e16 (d1 x1 x1) x1)) : (op (d1 x1 (d1 x1 x1)) (op (d1 x1 x1) (d1 x1 (d1 x1 x1)))) = (op (d1 x1 (d1 x1 x1)) x1)))
  have e783 : ∀ (x0 x1 : M), (d1 (op (d1 x0 (d1 x0 x0)) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e761 x1 x0).symm) : (d1 (op (d1 x0 (d1 x0 x0)) x0) x1) = (d1 (op x1 x0) x1)).trans ((e17 x1 x0) : (d1 (op x1 x0) x1) = x0))
  have e832 : ∀ (x1 x2 : M), (op (d1 (d1 x2 x1) (d1 (d1 x2 x1) (d1 x2 x1))) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (d1 h (d1 h h)) h), (e783 h x1)⟩) (op (d1 (d1 x2 x1) (d1 (d1 x2 x1) (d1 x2 x1))) (d1 x2 x1)) x2 (e783 (d1 x2 x1) x1)
  obtain ⟨d2, e833⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (d1 x0 (d1 x0 x0)) x0) := ⟨fun x0 => (op (d1 x0 (d1 x0 x0)) x0), fun x0 => rfl⟩
  have e835 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e833 x0)) : (d1 (d2 x0) x1) = (d1 (op (d1 x0 (d1 x0 x0)) x0) x1)).trans ((e783 x0 x1) : (d1 (op (d1 x0 (d1 x0 x0)) x0) x1) = x0))
  have e836 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = x0 := fun x0 x1 => (((e833 (d1 x0 x1)) : (d2 (d1 x0 x1)) = (op (d1 (d1 x0 x1) (d1 (d1 x0 x1) (d1 x0 x1))) (d1 x0 x1))).trans ((e832 x1 x0) : (op (d1 (d1 x0 x1) (d1 (d1 x0 x1) (d1 x0 x1))) (d1 x0 x1)) = x0))
  have e856 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e835 x1 x0).symm) : (op x0 x1) = (op x0 (d1 (d2 x1) x0))).trans ((e16 x0 (d2 x1)) : (op x0 (d1 (d2 x1) x0)) = (d2 x1)))
  have e857 : ∀ (x0 x1 : M), (i1 (op x0 (d2 x0)) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 (op h (d2 x0)) x1)) (e835 x0 x1).symm) : (i1 (op x0 (d2 x0)) x1) = (i1 (op (d1 (d2 x0) x1) (d2 x0)) x1)).trans ((e28 (d2 x0) x1) : (i1 (op (d1 (d2 x0) x1) (d2 x0)) x1) = (d1 (d2 x0) x1))).trans ((e835 x0 x1) : (d1 (d2 x0) x1) = x0))
  have e894 : ∀ (x0 : M), (i1 (d1 x0 x0) x0) = x0 := fun x0 => ((((e836 (i1 (d1 x0 x0) x0) x0).symm : (i1 (d1 x0 x0) x0) = (d2 (d1 (i1 (d1 x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h)) (e700 x0)) : (d2 (d1 (i1 (d1 x0 x0) x0) x0)) = (d2 (d1 x0 (d1 x0 x0))))).trans ((e836 x0 (d1 x0 x0)) : (d2 (d1 x0 (d1 x0 x0))) = x0))
  have e895 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e836 x0 x2).symm) : (d1 x0 x1) = (d1 (d2 (d1 x0 x2)) x1)).trans ((e835 (d1 x0 x2) x1) : (d1 (d2 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e933 : ∀ (x0 : M), (i1 x0 (d2 x0)) = (d2 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h (d2 x0))) (e835 x0 (d2 x0)).symm) : (i1 x0 (d2 x0)) = (i1 (d1 (d2 x0) (d2 x0)) (d2 x0))).trans ((e894 (d2 x0)) : (i1 (d1 (d2 x0) (d2 x0)) (d2 x0)) = (d2 x0)))
  have e948 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e895 x0 x0 x1).symm) : (i1 (d1 x0 x1) x0) = (i1 (d1 x0 x0) x0)).trans ((e894 x0) : (i1 (d1 x0 x0) x0) = x0))
  have e961 : ∀ (x0 x1 : M), (i1 (d2 (d2 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e856 x0 (d2 x0)).symm) : (i1 (d2 (d2 x0)) x1) = (i1 (op x0 (d2 x0)) x1)).trans ((e857 x0 x1) : (i1 (op x0 (d2 x0)) x1) = x0))
  have e962 : ∀ (x1 x2 : M), (d2 (d2 (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(d2 (d2 h)), (e961 h x1)⟩) (d2 (d2 (i1 x2 x1))) x2 (e961 (i1 x2 x1) x1)
  have e963 : ∀ (x0 x1 : M), (d2 (d2 (i1 x0 x1))) = x0 := fun x0 x1 => ((e962 x1 x0) : (d2 (d2 (i1 x0 x1))) = x0)
  have e971 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x1)) = (d2 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 h (d1 x1 x1))) (e961 x0 (d1 x1 x1)).symm) : (d1 x0 (d1 x1 x1)) = (d1 (i1 (d2 (d2 x0)) (d1 x1 x1)) (d1 x1 x1))).trans ((e651 (d2 (d2 x0)) x1) : (d1 (i1 (d2 (d2 x0)) (d1 x1 x1)) (d1 x1 x1)) = (op (d2 (d2 x0)) x1))).trans ((e856 (d2 (d2 x0)) x1) : (op (d2 (d2 x0)) x1) = (d2 x1)))
  have e973 : ∀ (x0 : M), (d2 (d2 (d2 x0))) = x0 := fun x0 => (((e933 (d2 (d2 x0))).symm : (d2 (d2 (d2 x0))) = (i1 (d2 (d2 x0)) (d2 (d2 (d2 x0))))).trans ((e961 x0 (d2 (d2 (d2 x0)))) : (i1 (d2 (d2 x0)) (d2 (d2 (d2 x0)))) = x0))
  have e978 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 (d2 x0)) := fun x0 x1 => (((e963 (d1 x0 x1) x0).symm : (d1 x0 x1) = (d2 (d2 (i1 (d1 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (d2 (d2 h))) (e948 x0 x1)) : (d2 (d2 (i1 (d1 x0 x1) x0))) = (d2 (d2 x0))))
  have e988 : ∀ (x0 x1 : M), (d2 x0) = (d2 (d2 x1)) := fun x0 x1 => ((((e971 x1 x0).symm : (d2 x0) = (d1 x1 (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e978 x0 x0)) : (d1 x1 (d1 x0 x0)) = (d1 x1 (d2 (d2 x0))))).trans ((e978 x1 (d2 (d2 x0))) : (d1 x1 (d2 (d2 x0))) = (d2 (d2 x1))))
  have e989 : ∀ (x0 x1 : M), (d2 (d2 x0)) = x1 := fun x0 x1 => (((e988 (d2 (d2 x1)) x0).symm : (d2 (d2 x0)) = (d2 (d2 (d2 x1)))).trans ((e973 x1) : (d2 (d2 (d2 x1))) = x1))
  intro ua ub
  exact (e989 ua ua).symm.trans (e989 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x1 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

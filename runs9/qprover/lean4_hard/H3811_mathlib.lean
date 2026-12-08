import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x1 x2))) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x1 x2))) (op (op x0 x1) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x0 x1))) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x0 x1))) (op (op x2 x0) x2)) x0) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 (op c910 (op c910 c900))) (op (op c900 c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 (op c910 c900))) h) c910)) s2_4) : (op (op (op c910 (op c910 (op c910 c900))) (op (op c900 c910) c900)) c910) = (op (op (op c910 (op c910 (op c910 c900))) (op (op c901 c910) c901)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 (op c910 (op c910 c900))) (op (op c901 c910) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x0 x1))) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x0 x1))) (op (op x2 x0) x2)) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e13 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 (op x0 x1))) (op (op (op x3 x0) x0) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 (op x0 x1))) (op (op h x0) h)), (e6 x0 x1 h)⟩) (op (op x0 (op x0 (op x0 x1))) (op (op (op x3 x0) x0) (op x3 x0))) x3 (e6 x0 x1 (op x3 x0))
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x1 (op x1 x0))) (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x1 x0))) (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e14 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op x1 (op x1 x0))) (op (op x0 x1) x0)) x1)).trans ((e6 x1 x0 x0) : (op (op (op x1 (op x1 (op x1 x0))) (op (op x0 x1) x0)) x1) = x0))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e14 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op x1 (op x1 (op x0 x1)))) (op (op (op x0 x1) x1) (op x0 x1)))).trans ((e13 x1 (op x0 x1) x0) : (op (op x1 (op x1 (op x1 (op x0 x1)))) (op (op (op x0 x1) x1) (op x0 x1))) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x0 x1))) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 (op x0 x1))) h) x0)) (e7 x2 x0).symm) : (op (op (op x0 (op x0 (op x0 x1))) x2) x0) = (op (op (op x0 (op x0 (op x0 x1))) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0)).trans ((e6 x0 x1 (i1 x2 x0)) : (op (op (op x0 (op x0 (op x0 x1))) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0) = (i1 x2 x0)))
  have e31 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = (d1 x0 (i1 x0 x1)) := fun x0 x1 => (((e17 (op (i1 x0 x1) x1) (i1 x0 x1)).symm : (op (i1 x0 x1) x1) = (d1 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e7 x0 x1)) : (d1 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1)) = (d1 x0 (i1 x0 x1))))
  have e42 : ∀ (x0 x1 : M), (d1 (d1 x0 (i1 x0 x1)) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e31 x0 x1).symm) : (d1 (d1 x0 (i1 x0 x1)) x1) = (d1 (op (i1 x0 x1) x1) x1)).trans ((e17 (i1 x0 x1) x1) : (d1 (op (i1 x0 x1) x1) x1) = (i1 x0 x1)))
  have e58 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1) (op (d1 x0 x1) x0)) x2) (d1 x0 x1)) = (i1 x2 (d1 x0 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (d1 x0 x1) (op (d1 x0 x1) h)) x2) (d1 x0 x1))) (e16 x0 x1).symm) : (op (op (op (d1 x0 x1) (op (d1 x0 x1) x0)) x2) (d1 x0 x1)) = (op (op (op (d1 x0 x1) (op (d1 x0 x1) (op (d1 x0 x1) x1))) x2) (d1 x0 x1))).trans ((e23 (d1 x0 x1) x1 x2) : (op (op (op (d1 x0 x1) (op (d1 x0 x1) (op (d1 x0 x1) x1))) x2) (d1 x0 x1)) = (i1 x2 (d1 x0 x1))))
  have e59 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x0 x1))) x2) = (d1 (i1 x2 x0) x0) := fun x0 x1 x2 => (((e17 (op (op x0 (op x0 (op x0 x1))) x2) x0).symm : (op (op x0 (op x0 (op x0 x1))) x2) = (d1 (op (op (op x0 (op x0 (op x0 x1))) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e23 x0 x1 x2)) : (d1 (op (op (op x0 (op x0 (op x0 x1))) x2) x0) x0) = (d1 (i1 x2 x0) x0)))
  have e67 : ∀ (x0 x1 : M), (i1 (d1 (i1 x0 x0) x0) (op x0 (op x0 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x0 (op x0 x1)))) (e59 x0 x1 x0).symm) : (i1 (d1 (i1 x0 x0) x0) (op x0 (op x0 x1))) = (i1 (op (op x0 (op x0 (op x0 x1))) x0) (op x0 (op x0 x1)))).trans ((e8 x0 (op x0 (op x0 x1))) : (i1 (op (op x0 (op x0 (op x0 x1))) x0) (op x0 (op x0 x1))) = x0))
  have e1409 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x0 x0)) = (i1 x1 (d1 x0 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op h x1) (d1 x0 x0))) (e16 x0 x0).symm) : (op (op x0 x1) (d1 x0 x0)) = (op (op (op (d1 x0 x0) x0) x1) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (op (op (op (d1 x0 x0) h) x1) (d1 x0 x0))) (e16 x0 x0).symm) : (op (op (op (d1 x0 x0) x0) x1) (d1 x0 x0)) = (op (op (op (d1 x0 x0) (op (d1 x0 x0) x0)) x1) (d1 x0 x0)))).trans ((e58 x0 x0 x1) : (op (op (op (d1 x0 x0) (op (d1 x0 x0) x0)) x1) (d1 x0 x0)) = (i1 x1 (d1 x0 x0))))
  have e1452 : ∀ (x0 x1 : M), (d1 (i1 x0 (d1 x1 x1)) (d1 x1 x1)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x1))) (e1409 x1 x0).symm) : (d1 (i1 x0 (d1 x1 x1)) (d1 x1 x1)) = (d1 (op (op x1 x0) (d1 x1 x1)) (d1 x1 x1))).trans ((e17 (op x1 x0) (d1 x1 x1)) : (d1 (op (op x1 x0) (d1 x1 x1)) (d1 x1 x1)) = (op x1 x0)))
  have e1511 : ∀ (x0 x1 : M), (op x0 (op (op x1 (d1 x0 x0)) x1)) = (d1 x1 (d1 x0 x0)) := fun x0 x1 => (((e1452 (op (op x1 (d1 x0 x0)) x1) x0).symm : (op x0 (op (op x1 (d1 x0 x0)) x1)) = (d1 (i1 (op (op x1 (d1 x0 x0)) x1) (d1 x0 x0)) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 x0 x0))) (e8 x1 (d1 x0 x0))) : (d1 (i1 (op (op x1 (d1 x0 x0)) x1) (d1 x0 x0)) (d1 x0 x0)) = (d1 x1 (d1 x0 x0))))
  have e1548 : ∀ (x0 x1 : M), (i1 (d1 (i1 x0 x0) x0) (op x0 (d1 x1 (d1 x0 x0)))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d1 (i1 x0 x0) x0) (op x0 h))) (e1511 x0 x1).symm) : (i1 (d1 (i1 x0 x0) x0) (op x0 (d1 x1 (d1 x0 x0)))) = (i1 (d1 (i1 x0 x0) x0) (op x0 (op x0 (op (op x1 (d1 x0 x0)) x1))))).trans ((e67 x0 (op (op x1 (d1 x0 x0)) x1)) : (i1 (d1 (i1 x0 x0) x0) (op x0 (op x0 (op (op x1 (d1 x0 x0)) x1)))) = x0))
  have e1603 : ∀ (x0 x1 : M), (i1 (d1 (i1 x0 x0) x0) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d1 (i1 x0 x0) x0) (op x0 h))) (e17 x1 (d1 x0 x0)).symm) : (i1 (d1 (i1 x0 x0) x0) (op x0 x1)) = (i1 (d1 (i1 x0 x0) x0) (op x0 (d1 (op x1 (d1 x0 x0)) (d1 x0 x0))))).trans ((e1548 x0 (op x1 (d1 x0 x0))) : (i1 (d1 (i1 x0 x0) x0) (op x0 (d1 (op x1 (d1 x0 x0)) (d1 x0 x0)))) = x0))
  have e1630 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 (d1 (i1 x0 x0) x0) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x0 x1))) (e1603 x0 x1).symm) : (op x0 (op x0 x1)) = (op (i1 (d1 (i1 x0 x0) x0) (op x0 x1)) (op x0 x1))).trans ((e31 (d1 (i1 x0 x0) x0) (op x0 x1)) : (op (i1 (d1 (i1 x0 x0) x0) (op x0 x1)) (op x0 x1)) = (d1 (d1 (i1 x0 x0) x0) (i1 (d1 (i1 x0 x0) x0) (op x0 x1))))).trans ((congrArg (fun (h : M) => (d1 (d1 (i1 x0 x0) x0) h)) (e1603 x0 x1)) : (d1 (d1 (i1 x0 x0) x0) (i1 (d1 (i1 x0 x0) x0) (op x0 x1))) = (d1 (d1 (i1 x0 x0) x0) x0)))
  have e1666 : ∀ (x0 x1 : M), (i1 (d1 (i1 x0 x0) x0) (d1 x1 (d1 x0 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d1 (i1 x0 x0) x0) h)) (e1511 x0 x1).symm) : (i1 (d1 (i1 x0 x0) x0) (d1 x1 (d1 x0 x0))) = (i1 (d1 (i1 x0 x0) x0) (op x0 (op (op x1 (d1 x0 x0)) x1)))).trans ((e1603 x0 (op (op x1 (d1 x0 x0)) x1)) : (i1 (d1 (i1 x0 x0) x0) (op x0 (op (op x1 (d1 x0 x0)) x1))) = x0))
  have e1775 : ∀ (x0 x1 : M), (op (d1 x0 x0) (op (d1 x0 x0) x1)) = x0 := fun x0 x1 => ((((e1630 (d1 x0 x0) x1) : (op (d1 x0 x0) (op (d1 x0 x0) x1)) = (d1 (d1 (i1 (d1 x0 x0) (d1 x0 x0)) (d1 x0 x0)) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 x0 x0))) (e1452 (d1 x0 x0) x0)) : (d1 (d1 (i1 (d1 x0 x0) (d1 x0 x0)) (d1 x0 x0)) (d1 x0 x0)) = (d1 (op x0 (d1 x0 x0)) (d1 x0 x0)))).trans ((e17 x0 (d1 x0 x0)) : (d1 (op x0 (d1 x0 x0)) (d1 x0 x0)) = x0))
  have e1912 : ∀ (x0 x1 : M), (i1 (d1 (i1 x0 x0) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d1 (i1 x0 x0) x0) h)) (e17 x1 (d1 x0 x0)).symm) : (i1 (d1 (i1 x0 x0) x0) x1) = (i1 (d1 (i1 x0 x0) x0) (d1 (op x1 (d1 x0 x0)) (d1 x0 x0)))).trans ((e1666 x0 (op x1 (d1 x0 x0))) : (i1 (d1 (i1 x0 x0) x0) (d1 (op x1 (d1 x0 x0)) (d1 x0 x0))) = x0))
  obtain ⟨d2, e1957⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 (i1 x0 x0) x0) := ⟨fun x0 => (d1 (i1 x0 x0) x0), fun x0 => rfl⟩
  have e1958 : ∀ (x0 : M), (d1 (i1 x0 x0) x0) = (d2 x0) := fun x0 => ((e1957 x0).symm : (d1 (i1 x0 x0) x0) = (d2 x0))
  have e1959 : ∀ (x0 x1 : M), (i1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e1957 x0)) : (i1 (d2 x0) x1) = (i1 (d1 (i1 x0 x0) x0) x1)).trans ((e1912 x0 x1) : (i1 (d1 (i1 x0 x0) x0) x1) = x0))
  have e2007 : ∀ (x0 x1 : M), (op x0 x1) = (d1 (d2 x0) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e1959 x0 x1).symm) : (op x0 x1) = (op (i1 (d2 x0) x1) x1)).trans ((e31 (d2 x0) x1) : (op (i1 (d2 x0) x1) x1) = (d1 (d2 x0) (i1 (d2 x0) x1)))).trans ((congrArg (fun (h : M) => (d1 (d2 x0) h)) (e1959 x0 x1)) : (d1 (d2 x0) (i1 (d2 x0) x1)) = (d1 (d2 x0) x0)))
  have e2008 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0) x0) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 (d1 (d2 x0) h) x1)) (e1959 x0 x1).symm) : (d1 (d1 (d2 x0) x0) x1) = (d1 (d1 (d2 x0) (i1 (d2 x0) x1)) x1)).trans ((e42 (d2 x0) x1) : (d1 (d1 (d2 x0) (i1 (d2 x0) x1)) x1) = (i1 (d2 x0) x1))).trans ((e1959 x0 x1) : (i1 (d2 x0) x1) = x0))
  have e2087 : ∀ (x0 : M), (d1 x0 (d2 x0)) = (d2 (d2 x0)) := fun x0 => (((congrArg (fun (h : M) => (d1 h (d2 x0))) (e1959 x0 (d2 x0)).symm) : (d1 x0 (d2 x0)) = (d1 (i1 (d2 x0) (d2 x0)) (d2 x0))).trans ((e1958 (d2 x0)) : (d1 (i1 (d2 x0) (d2 x0)) (d2 x0)) = (d2 (d2 x0))))
  have e2175 : ∀ (x1 x2 : M), (d1 (d2 (d1 x2 x1)) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(d1 (d2 h) h), (e2008 h x1)⟩) (d1 (d2 (d1 x2 x1)) (d1 x2 x1)) x2 (e2008 (d1 x2 x1) x1)
  have e2176 : ∀ (x0 x1 : M), (d1 (d2 (d1 x0 x1)) (d1 x0 x1)) = x0 := fun x0 x1 => ((e2175 x1 x0) : (d1 (d2 (d1 x0 x1)) (d1 x0 x1)) = x0)
  have e2186 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e2007 x0 x1)) : (d1 (op x0 x1) x2) = (d1 (d1 (d2 x0) x0) x2)).trans ((e2008 x0 x2) : (d1 (d1 (d2 x0) x0) x2) = x0))
  have e2210 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e2007 (d1 x0 x1) x2) : (op (d1 x0 x1) x2) = (d1 (d2 (d1 x0 x1)) (d1 x0 x1))).trans ((e2176 x0 x1) : (d1 (d2 (d1 x0 x1)) (d1 x0 x1)) = x0))
  have e2213 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e2176 x0 x2).symm) : (d1 x0 x1) = (d1 (d1 (d2 (d1 x0 x2)) (d1 x0 x2)) x1)).trans ((e2008 (d1 x0 x2) x1) : (d1 (d1 (d2 (d1 x0 x2)) (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e2227 : ∀ (x0 x1 : M), (d1 x0 x0) = (d1 x0 x1) := fun x0 x1 => (((e2186 (d1 x0 x0) (op (d1 x0 x0) x0) x1).symm : (d1 x0 x0) = (d1 (op (d1 x0 x0) (op (d1 x0 x0) x0)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e1775 x0 x0)) : (d1 (op (d1 x0 x0) (op (d1 x0 x0) x0)) x1) = (d1 x0 x1)))
  have e2310 : ∀ (x0 : M), (d1 x0 x0) = (d2 (d2 x0)) := fun x0 => (((e2227 x0 (d2 x0)) : (d1 x0 x0) = (d1 x0 (d2 x0))).trans ((e2087 x0) : (d1 x0 (d2 x0)) = (d2 (d2 x0))))
  have e2318 : ∀ (x0 x1 : M), (d2 (d2 (op x0 x1))) = x0 := fun x0 x1 => (((e2310 (op x0 x1)).symm : (d2 (d2 (op x0 x1))) = (d1 (op x0 x1) (op x0 x1))).trans ((e2186 x0 x1 (op x0 x1)) : (d1 (op x0 x1) (op x0 x1)) = x0))
  have e2319 : ∀ (x0 x1 : M), (op (d2 (d2 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e2310 x0).symm) : (op (d2 (d2 x0)) x1) = (op (d1 x0 x0) x1)).trans ((e2210 x0 x0 x1) : (op (d1 x0 x0) x1) = x0))
  have e2320 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 (d2 x0)) := fun x0 x1 => (((e2213 x0 x0 x1).symm : (d1 x0 x1) = (d1 x0 x0)).trans ((e2310 x0) : (d1 x0 x0) = (d2 (d2 x0))))
  have e2321 : ∀ (x1 x2 : M), (d2 (op (d2 x2) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(d2 (op h x1)), (e2318 h x1)⟩) (d2 (op (d2 x2) x1)) x2 (e2318 (d2 x2) x1)
  have e2322 : ∀ (x0 x1 : M), (d2 (op (d2 x0) x1)) = x0 := fun x0 x1 => ((e2321 x1 x0) : (d2 (op (d2 x0) x1)) = x0)
  have e2355 : ∀ (x0 : M), (d2 (d2 (d2 (d2 (d2 x0))))) = x0 := fun x0 => ((((e2320 (d2 (d2 (d2 x0))) x0).symm : (d2 (d2 (d2 (d2 (d2 x0))))) = (d1 (d2 (d2 (d2 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e2320 (d2 x0) x0).symm) : (d1 (d2 (d2 (d2 x0))) x0) = (d1 (d1 (d2 x0) x0) x0))).trans ((e2008 x0 x0) : (d1 (d1 (d2 x0) x0) x0) = x0))
  have e2356 : ∀ (x1 : M), (d2 (d2 (d2 (d2 (d2 x1))))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(d2 (d2 (d2 (d2 h)))), (e2355 h)⟩) (d2 (d2 (d2 (d2 (d2 x1))))) x1 (e2355 (d2 x1))
  obtain ⟨d3, e2357⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d2 (d2 (d2 x0)))) := ⟨fun x0 => (d2 (d2 (d2 (d2 x0)))), fun x0 => rfl⟩
  have e2359 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e2357 x0)) : (d2 (d3 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e2355 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e2360 : ∀ (x0 : M), (d3 (d2 x0)) = x0 := fun x0 => (((e2357 (d2 x0)) : (d3 (d2 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e2356 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e2366 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e2359 x0).symm) : (i1 x0 x1) = (i1 (d2 (d3 x0)) x1)).trans ((e1959 (d3 x0) x1) : (i1 (d2 (d3 x0)) x1) = (d3 x0)))
  have e2368 : ∀ (x0 x1 : M), (d2 (op x0 x1)) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1))) (e2359 x0).symm) : (d2 (op x0 x1)) = (d2 (op (d2 (d3 x0)) x1))).trans ((e2322 (d3 x0) x1) : (d2 (op (d2 (d3 x0)) x1)) = (d3 x0)))
  have e2369 : ∀ (x0 x1 : M), (op (d2 x0) x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 h) x1)) (e2359 x0).symm) : (op (d2 x0) x1) = (op (d2 (d2 (d3 x0))) x1)).trans ((e2319 (d3 x0) x1) : (op (d2 (d2 (d3 x0))) x1) = (d3 x0)))
  have e2381 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d3 x0)) := fun x0 x1 => (((e2360 (op x0 x1)).symm : (op x0 x1) = (d3 (d2 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e2368 x0 x1)) : (d3 (d2 (op x0 x1))) = (d3 (d3 x0))))
  have e2382 : ∀ (x0 x1 : M), (op (d3 x0) x1) = (d2 x1) := fun x0 x1 => ((((((congrArg (fun (h : M) => (op h x1)) (e2369 x0 (op (d2 x0) (op (d2 x0) x0))).symm) : (op (d3 x0) x1) = (op (op (d2 x0) (op (d2 x0) (op (d2 x0) x0))) x1)).trans ((e59 (d2 x0) x0 x1) : (op (op (d2 x0) (op (d2 x0) (op (d2 x0) x0))) x1) = (d1 (i1 x1 (d2 x0)) (d2 x0)))).trans ((congrArg (fun (h : M) => (d1 h (d2 x0))) (e2366 x1 (d2 x0))) : (d1 (i1 x1 (d2 x0)) (d2 x0)) = (d1 (d3 x1) (d2 x0)))).trans ((e2320 (d3 x1) (d2 x0)) : (d1 (d3 x1) (d2 x0)) = (d2 (d2 (d3 x1))))).trans ((congrArg (fun (h : M) => (d2 h)) (e2359 x1)) : (d2 (d2 (d3 x1))) = (d2 x1)))
  have e2385 : ∀ (x0 x1 : M), (d2 x0) = (d3 (d3 (d3 x1))) := fun x0 x1 => (((e2382 x1 x0).symm : (d2 x0) = (op (d3 x1) x0)).trans ((e2381 (d3 x1) x0) : (op (d3 x1) x0) = (d3 (d3 (d3 x1)))))
  have e2386 : ∀ (x0 x1 : M), (d3 (d3 (d3 x0))) = x1 := fun x0 x1 => (((e2385 (d3 x1) x0).symm : (d3 (d3 (d3 x0))) = (d2 (d3 x1))).trans ((e2359 x1) : (d2 (d3 x1)) = x1))
  intro ua ub
  exact (e2386 ua ua).symm.trans (e2386 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x1 x2))) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

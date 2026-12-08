import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 (op x3 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x3 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x3 x0))))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910 c900).symm : c900 = (op (op c900 c900) (op c900 (op (op c900 (op c910 c900)) (op c900 (op c900 c900)))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op c900 (op h (op c900 (op c900 c900)))))) s2_4) : (op (op c900 c900) (op c900 (op (op c900 (op c910 c900)) (op c900 (op c900 c900))))) = (op (op c900 c900) (op c900 (op (op c901 (op c910 c901)) (op c900 (op c900 c900))))))).trans ((s2_3 c900 c901 c910 c900) : (op (op c900 c900) (op c900 (op (op c901 (op c910 c901)) (op c900 (op c900 c900))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x3 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x3 x0))))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op x0 x0)) (op x1 (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op (op x0 (op x0 x0)) (op x1 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op x0 (op (op x1 (op x1 x1)) (op x0 (op x1 x0)))))).trans ((e4 x0 x1 x1 x1) : (op (op x0 x0) (op x0 (op (op x1 (op x1 x1)) (op x0 (op x1 x0))))) = x1))
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op x0 x0) (op x0 x4)) (op x2 (op (op x0 x0) (op x0 x4)))) (op x0 (op x3 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(op (op h (op x2 h)) (op x0 (op x3 x0))), (e4 x0 h x2 x3)⟩) (op (op (op (op x0 x0) (op x0 x4)) (op x2 (op (op x0 x0) (op x0 x4)))) (op x0 (op x3 x0))) x4 (e4 x0 (op (op x0 x0) (op x0 x4)) x2 x3)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x0)) (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (op x1 (op x0 x1))) = (d2 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (op x0 (op x0 x0)) (op x1 (op x0 x1))) = (d2 x0 x1))
  have e19 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((e16 (op (op x0 x0) (op x0 x1)) x0) : (d2 (op (op x0 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) (op x0 x1)) (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)))) (op x0 (op (op (op x0 x0) (op x0 x1)) x0)))).trans ((e15 x0 (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)) x1) : (op (op (op (op x0 x0) (op x0 x1)) (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)))) (op x0 (op (op (op x0 x0) (op x0 x1)) x0))) = x1))
  have e42 : ∀ (x0 x2 : M), (op (op x0 x0) (op x0 (d2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op x0 h)), (e19 x0 h)⟩) (op (op x0 x0) (op x0 (d2 x2 x0))) x2 (e19 x0 (d2 x2 x0))
  obtain ⟨d3, e43⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e45 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e43 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e19 x1 x0) : (d2 (op (op x1 x1) (op x1 x0)) x1) = x0))
  have e46 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e43 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op x1 x1) (op x1 (d2 x0 x1)))).trans ((e42 x1 x0) : (op (op x1 x1) (op x1 (d2 x0 x1))) = x0))
  have e48 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x0)) (op x2 (op x3 x2))) = (d2 x0 x2) := fun x0 x1 x2 x3 => (((e19 x2 (op (op x0 (op x1 x0)) (op x2 (op x3 x2)))).symm : (op (op x0 (op x1 x0)) (op x2 (op x3 x2))) = (d2 (op (op x2 x2) (op x2 (op (op x0 (op x1 x0)) (op x2 (op x3 x2))))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e4 x2 x0 x1 x3)) : (d2 (op (op x2 x2) (op x2 (op (op x0 (op x1 x0)) (op x2 (op x3 x2))))) x2) = (d2 x0 x2)))
  have e69 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d2 x0 (i1 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) h)) (e5 x1 x0).symm) : (op (op x0 (op x0 x0)) x1) = (op (op x0 (op x0 x0)) (op (i1 x1 x0) (op x0 (i1 x1 x0))))).trans ((e17 x0 (i1 x1 x0)) : (op (op x0 (op x0 x0)) (op (i1 x1 x0) (op x0 (i1 x1 x0)))) = (d2 x0 (i1 x1 x0))))
  have e138 : ∀ (x0 x1 x2 x3 : M), (d2 (i1 x0 x1) x2) = (op x0 (op x2 (op x3 x2))) := fun x0 x1 x2 x3 => (((e48 (i1 x0 x1) x1 x2 x3).symm : (d2 (i1 x0 x1) x2) = (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op x2 (op x3 x2)))).trans ((congrArg (fun (h : M) => (op h (op x2 (op x3 x2)))) (e5 x0 x1)) : (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op x2 (op x3 x2))) = (op x0 (op x2 (op x3 x2)))))
  have e162 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 (op x1 (op x2 x1)) x0)) = (d2 x0 x1) := fun x0 x1 x2 => (((e69 x0 (op x1 (op x2 x1))).symm : (d2 x0 (i1 (op x1 (op x2 x1)) x0)) = (op (op x0 (op x0 x0)) (op x1 (op x2 x1)))).trans ((e48 x0 x0 x1 x2) : (op (op x0 (op x0 x0)) (op x1 (op x2 x1))) = (d2 x0 x1)))
  have e178 : ∀ (x0 x1 x2 x3 : M), (d2 (i1 x0 x1) (i1 x2 x3)) = (op x0 x2) := fun x0 x1 x2 x3 => (((e138 x0 x1 (i1 x2 x3) x3) : (d2 (i1 x0 x1) (i1 x2 x3)) = (op x0 (op (i1 x2 x3) (op x3 (i1 x2 x3))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e5 x2 x3)) : (op x0 (op (i1 x2 x3) (op x3 (i1 x2 x3)))) = (op x0 x2)))
  have e185 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1) = (d3 (op x0 (op x2 (op x3 x2))) x2) := fun x0 x1 x2 x3 => (((e46 (i1 x0 x1) x2).symm : (i1 x0 x1) = (d3 (d2 (i1 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e138 x0 x1 x2 x3)) : (d3 (d2 (i1 x0 x1) x2) x2) = (d3 (op x0 (op x2 (op x3 x2))) x2)))
  have e223 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1) = (d3 (op x0 x2) (i1 x2 x3)) := fun x0 x1 x2 x3 => (((e46 (i1 x0 x1) (i1 x2 x3)).symm : (i1 x0 x1) = (d3 (d2 (i1 x0 x1) (i1 x2 x3)) (i1 x2 x3))).trans ((congrArg (fun (h : M) => (d3 h (i1 x2 x3))) (e178 x0 x1 x2 x3)) : (d3 (d2 (i1 x0 x1) (i1 x2 x3)) (i1 x2 x3)) = (d3 (op x0 x2) (i1 x2 x3))))
  have e513 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x0)) x1) = x0 := fun x0 x1 => (((((e185 (op x0 (op x0 x0)) x1 x0 x0) : (i1 (op x0 (op x0 x0)) x1) = (d3 (op (op x0 (op x0 x0)) (op x0 (op x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e69 x0 (op x0 (op x0 x0)))) : (d3 (op (op x0 (op x0 x0)) (op x0 (op x0 x0))) x0) = (d3 (d2 x0 (i1 (op x0 (op x0 x0)) x0)) x0))).trans ((congrArg (fun (h : M) => (d3 h x0)) (e162 x0 x0 x0)) : (d3 (d2 x0 (i1 (op x0 (op x0 x0)) x0)) x0) = (d3 (d2 x0 x0) x0))).trans ((e46 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e552 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op h h)), (e513 h x1)⟩) (op (i1 x2 x1) (op (i1 x2 x1) (i1 x2 x1))) x2 (e513 (i1 x2 x1) x1)
  obtain ⟨d5, e553⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e555 : ∀ (x0 x1 : M), (i1 (d5 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e553 x0)) : (i1 (d5 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e513 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e556 : ∀ (x0 x1 : M), (d5 (i1 x0 x1)) = x0 := fun x0 x1 => (((e553 (i1 x0 x1)) : (d5 (i1 x0 x1)) = (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e552 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1))) = x0))
  have e569 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d5 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e555 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (i1 (d5 x0) x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 (i1 (d5 x0) x1)))) (e555 x0 x1).symm) : (op x0 (op x1 (i1 (d5 x0) x1))) = (op (i1 (d5 x0) x1) (op x1 (i1 (d5 x0) x1))))).trans ((e5 (d5 x0) x1) : (op (i1 (d5 x0) x1) (op x1 (i1 (d5 x0) x1))) = (d5 x0)))
  have e572 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 x1 x2)) = (op (d5 x0) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (i1 x1 x2))) (e555 x0 x0).symm) : (d2 x0 (i1 x1 x2)) = (d2 (i1 (d5 x0) x0) (i1 x1 x2))).trans ((e178 (d5 x0) x0 x1 x2) : (d2 (i1 (d5 x0) x0) (i1 x1 x2)) = (op (d5 x0) x1)))
  have e575 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (d3 (op x0 (d5 x2)) x2) := fun x0 x1 x2 => (((e223 x0 x1 (d5 x2) x0) : (i1 x0 x1) = (d3 (op x0 (d5 x2)) (i1 (d5 x2) x0))).trans ((congrArg (fun (h : M) => (d3 (op x0 (d5 x2)) h)) (e555 x2 x0)) : (d3 (op x0 (d5 x2)) (i1 (d5 x2) x0)) = (d3 (op x0 (d5 x2)) x2)))
  have e635 : ∀ (x0 x1 : M), (op (d5 x0) (d5 x1)) = (d2 x0 x1) := fun x0 x1 => (((e572 x0 (d5 x1) x0).symm : (op (d5 x0) (d5 x1)) = (d2 x0 (i1 (d5 x1) x0))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e555 x1 x0)) : (d2 x0 (i1 (d5 x1) x0)) = (d2 x0 x1)))
  have e674 : ∀ (x0 x1 : M), (d5 (d3 (op x0 (d5 x1)) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h)) (e575 x0 x0 x1).symm) : (d5 (d3 (op x0 (d5 x1)) x1)) = (d5 (i1 x0 x0))).trans ((e556 x0 x0) : (d5 (i1 x0 x0)) = x0))
  obtain ⟨d6, e679⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (d3 (op x0 (d5 x0)) x0) := ⟨fun x0 => (d3 (op x0 (d5 x0)) x0), fun x0 => rfl⟩
  have e681 : ∀ (x0 : M), (d5 (d6 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d5 h)) (e679 x0)) : (d5 (d6 x0)) = (d5 (d3 (op x0 (d5 x0)) x0))).trans ((e674 x0 x0) : (d5 (d3 (op x0 (d5 x0)) x0)) = x0))
  have e689 : ∀ (x0 x1 : M), (op (d5 x0) x1) = (d2 x0 (d6 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0) h)) (e681 x1).symm) : (op (d5 x0) x1) = (op (d5 x0) (d5 (d6 x1)))).trans ((e635 x0 (d6 x1)) : (op (d5 x0) (d5 (d6 x1))) = (d2 x0 (d6 x1))))
  have e714 : ∀ (x0 x1 : M), (op x0 (d2 x1 (d6 x0))) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e689 x1 x0).symm) : (op x0 (d2 x1 (d6 x0))) = (op x0 (op (d5 x1) x0))).trans ((e569 x0 (d5 x1)) : (op x0 (op (d5 x1) x0)) = (d5 x0)))
  have e729 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e45 x1 (d6 x0)).symm) : (op x0 x1) = (op x0 (d2 (d3 x1 (d6 x0)) (d6 x0)))).trans ((e714 x0 (d3 x1 (d6 x0))) : (op x0 (d2 (d3 x1 (d6 x0)) (d6 x0))) = (d5 x0)))
  have e737 : ∀ (x0 x1 : M), (d5 (d5 x0)) = x1 := fun x0 x1 => ((((e729 (d5 x0) (d1 x1 x0)).symm : (d5 (d5 x0)) = (op (d5 x0) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (op h (d1 x1 x0))) (e729 x0 x0).symm) : (op (d5 x0) (d1 x1 x0)) = (op (op x0 x0) (d1 x1 x0)))).trans ((e12 x0 x1) : (op (op x0 x0) (d1 x1 x0)) = x1))
  intro ua ub
  exact (e737 ua ua).symm.trans (e737 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x2) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x2) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c900 c900) c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op h (op (op c900 c900) c910))))) s2_4) : (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c900 c900) c910)))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) c910)))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x2) x0)))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x0 x0) x3) x0) (op (op x2 x2) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (op (op x2 x2) x0))), (e4 x0 h x2)⟩) (op x0 (op (op (op (op x0 x0) x3) x0) (op (op x2 x2) x0))) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x1 x1) x0))))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x1 x1) x0)))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op x0 (op (op (op (op x0 x0) x1) x0) (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0)))).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0))) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x2 x2) x0))) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x2 x2) x0))) = x1)
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) (op x0 x3)) x0) (op (op x2 x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(op (op h x0) (op (op x2 x2) x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 x0) (op x0 x3)) x0) (op (op x2 x2) x0)) x3 (e4 x0 (op (op x0 x0) (op x0 x3)) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op (op x0 x0) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 x0) x1)), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x0 x0) x1)) = (d2 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (op x0 x1) (op (op x0 x0) x1)) = (d2 x0 x1))
  have e18 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (e16 x1 x0)) : (op (op x0 x0) (op x0 (d2 x1 x0))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x1 x1) x0))))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x1 x1) x0)))) = x1))
  have e19 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((e16 (op (op x0 x0) (op x0 x1)) x0) : (d2 (op (op x0 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) (op x0 x1)) x0) (op (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1))) x0))).trans ((e15 x0 (op (op x0 x0) (op x0 x1)) x1) : (op (op (op (op x0 x0) (op x0 x1)) x0) (op (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1))) x0)) = x1))
  have e26 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e31 : ∀ (x0 x2 : M), (op x0 (d2 (op (op x0 x0) x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (d2 h x0)), (e18 x0 h)⟩) (op x0 (d2 (op (op x0 x0) x2) x0)) x2 (e18 x0 (op (op x0 x0) x2))
  have e32 : ∀ (x0 x1 : M), (op x0 (d2 (op (op x0 x0) x1) x0)) = x1 := fun x0 x1 => ((e31 x0 x1) : (op x0 (d2 (op (op x0 x0) x1) x0)) = x1)
  have e37 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e13 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op (op x0 x0) (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e18 x0 x1)) : (d1 (op (op x0 x0) (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e38 : ∀ (x0 x2 : M), (op (op x0 x0) (op x0 (d2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op x0 h)), (e19 x0 h)⟩) (op (op x0 x0) (op x0 (d2 x2 x0))) x2 (e19 x0 (d2 x2 x0))
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d3 x1 x0))
  have e41 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e39 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e19 x1 x0) : (d2 (op (op x1 x1) (op x1 x0)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e39 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op x1 x1) (op x1 (d2 x0 x1)))).trans ((e38 x1 x0) : (op (op x1 x1) (op x1 (d2 x0 x1))) = x0))
  have e54 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e40 x1 x0).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x1 x1) (op x1 x0)) x1)).trans ((e13 x1 (op x1 x0)) : (d1 (op (op x1 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e55 : ∀ (x0 x1 : M), (d1 (op (d3 x0 x0) x1) (op x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x1) (op x0 x0))) (e40 x0 x0).symm) : (d1 (op (d3 x0 x0) x1) (op x0 x0)) = (d1 (op (op (op x0 x0) (op x0 x0)) x1) (op x0 x0))).trans ((e13 (op x0 x0) x1) : (d1 (op (op (op x0 x0) (op x0 x0)) x1) (op x0 x0)) = x1))
  have e62 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 (d2 x0 x0) x0) := fun x0 => (((e13 x0 (op (op x0 x0) x0)).symm : (op (op x0 x0) x0) = (d1 (op (op x0 x0) (op (op x0 x0) x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e17 x0 x0)) : (d1 (op (op x0 x0) (op (op x0 x0) x0)) x0) = (d1 (d2 x0 x0) x0)))
  have e69 : ∀ (x0 x1 : M), (i1 x0 (d2 (op (op x1 x1) x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (op (op x1 x1) x0) x1))) (e32 x1 x0).symm) : (i1 x0 (d2 (op (op x1 x1) x0) x1)) = (i1 (op x1 (d2 (op (op x1 x1) x0) x1)) (d2 (op (op x1 x1) x0) x1))).trans ((e6 x1 (d2 (op (op x1 x1) x0) x1)) : (i1 (op x1 (d2 (op (op x1 x1) x0) x1)) (d2 (op (op x1 x1) x0) x1)) = x1))
  have e76 : ∀ (x0 x1 : M), (i1 (i1 x0 (d1 x0 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e26 x1 x0).symm) : (i1 (i1 x0 (d1 x0 x1)) x1) = (i1 (op x1 x1) x1)).trans ((e6 x1 x1) : (i1 (op x1 x1) x1) = x1))
  have e77 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 x1))) (e26 x1 x0).symm) : (op (i1 x0 (d1 x0 x1)) (d1 x2 x1)) = (op (op x1 x1) (d1 x2 x1))).trans ((e12 x1 x2) : (op (op x1 x1) (d1 x2 x1)) = x2))
  have e79 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e26 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e13 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  have e88 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x1))) (e37 x1 x0).symm) : (i1 (d1 x0 x1) (d2 x0 x1)) = (i1 (op x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e6 x1 (d2 x0 x1)) : (i1 (op x1 (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e111 : ∀ (x0 : M), (d1 (d1 (d2 x0 x0) x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e62 x0).symm) : (d1 (d1 (d2 x0 x0) x0) x0) = (d1 (op (op x0 x0) x0) x0)).trans ((e13 x0 x0) : (d1 (op (op x0 x0) x0) x0) = x0))
  have e119 : ∀ (x0 x2 : M), (d2 (op (op (i1 x0 x2) (i1 x0 x2)) x0) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (op (op h h) x0) h), (e69 x0 h)⟩) (d2 (op (op (i1 x0 x2) (i1 x0 x2)) x0) (i1 x0 x2)) x2 (e69 x0 (i1 x0 x2))
  obtain ⟨d4, e120⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (op (op x0 x0) x1) x0) := ⟨fun x0 x1 => (d2 (op (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e122 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e120 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d2 (op (op x1 x1) x0) x1))).trans ((e69 x0 x1) : (i1 x0 (d2 (op (op x1 x1) x0) x1)) = x1))
  have e123 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e120 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (d2 (op (op (i1 x0 x1) (i1 x0 x1)) x0) (i1 x0 x1))).trans ((e119 x0 x1) : (d2 (op (op (i1 x0 x1) (i1 x0 x1)) x0) (i1 x0 x1)) = x1))
  have e128 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e122 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (i1 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e5 x1 (d4 x0 x1)) : (op (i1 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e130 : ∀ (x0 x1 : M), (d4 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x0 x1))) (e6 x0 x1).symm) : (d4 x0 (op x0 x1)) = (d4 (i1 (op x0 x1) x1) (op x0 x1))).trans ((e123 (op x0 x1) x1) : (d4 (i1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e146 : ∀ (x0 x1 : M), (d1 x0 (op x1 x1)) = (d4 (d3 x1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e128 (d3 x1 x1) x0).symm) : (d1 x0 (op x1 x1)) = (d1 (op (d3 x1 x1) (d4 (d3 x1 x1) x0)) (op x1 x1))).trans ((e55 x1 (d4 (d3 x1 x1) x0)) : (d1 (op (d3 x1 x1) (d4 (d3 x1 x1) x0)) (op x1 x1)) = (d4 (d3 x1 x1) x0)))
  have e161 : ∀ (x0 x1 x3 : M), (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (i1 x0 (d1 x0 x1)) h), (e79 x0 x1 h)⟩) (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) x3 (e79 x0 x1 (d1 x3 x1))
  obtain ⟨d5, e162⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e163 : ∀ (x0 x1 : M), (op (i1 x0 (d1 x0 x1)) x0) = (d5 x0 x1) := fun x0 x1 => ((e162 x0 x1).symm : (op (i1 x0 (d1 x0 x1)) x0) = (d5 x0 x1))
  have e164 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e162 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op (i1 x0 (d1 x0 x1)) x0) x1)).trans ((e79 x0 x1 x0) : (d1 (op (i1 x0 (d1 x0 x1)) x0) x1) = x0))
  have e165 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e162 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1))).trans ((e161 (d1 x0 x1) x1 x0) : (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1)) = x0))
  have e171 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e164 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d5 x1 x0) x0))).trans ((e12 x0 (d5 x1 x0)) : (op (op x0 x0) (d1 (d5 x1 x0) x0)) = (d5 x1 x0)))
  have e174 : ∀ (x0 x1 : M), (i1 x0 (d2 (d5 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (d5 x0 x1) x1))) (e164 x0 x1).symm) : (i1 x0 (d2 (d5 x0 x1) x1)) = (i1 (d1 (d5 x0 x1) x1) (d2 (d5 x0 x1) x1))).trans ((e88 (d5 x0 x1) x1) : (i1 (d1 (d5 x0 x1) x1) (d2 (d5 x0 x1) x1)) = x1))
  have e179 : ∀ (x0 x1 x2 : M), (op (i1 x0 (d1 x0 x1)) x2) = (d5 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 (d1 x0 x1)) h)) (e164 x2 x1).symm) : (op (i1 x0 (d1 x0 x1)) x2) = (op (i1 x0 (d1 x0 x1)) (d1 (d5 x2 x1) x1))).trans ((e77 x0 x1 (d5 x2 x1)) : (op (i1 x0 (d1 x0 x1)) (d1 (d5 x2 x1) x1)) = (d5 x2 x1)))
  have e182 : ∀ (x0 x1 : M), (d5 (op x0 x1) x0) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x0)) (e54 x1 x0).symm) : (d5 (op x0 x1) x0) = (d5 (d1 (d3 x1 x0) x0) x0)).trans ((e165 (d3 x1 x0) x0) : (d5 (d1 (d3 x1 x0) x0) x0) = (d3 x1 x0)))
  have e183 : ∀ (x0 : M), (d1 (d2 x0 x0) x0) = (d5 x0 x0) := fun x0 => (((e165 (d1 (d2 x0 x0) x0) x0).symm : (d1 (d2 x0 x0) x0) = (d5 (d1 (d1 (d2 x0 x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e111 x0)) : (d5 (d1 (d1 (d2 x0 x0) x0) x0) x0) = (d5 x0 x0)))
  have e184 : ∀ (x0 x1 : M), (i1 (d5 x0 x1) x0) = (i1 x0 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e163 x0 x1).symm) : (i1 (d5 x0 x1) x0) = (i1 (op (i1 x0 (d1 x0 x1)) x0) x0)).trans ((e6 (i1 x0 (d1 x0 x1)) x0) : (i1 (op (i1 x0 (d1 x0 x1)) x0) x0) = (i1 x0 (d1 x0 x1))))
  have e211 : ∀ (x0 x2 : M), (d2 (d5 x0 (i1 x0 x2)) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (d5 x0 h) h), (e174 x0 h)⟩) (d2 (d5 x0 (i1 x0 x2)) (i1 x0 x2)) x2 (e174 x0 (i1 x0 x2))
  have e212 : ∀ (x0 x1 : M), (d2 (d5 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => ((e211 x0 x1) : (d2 (d5 x0 (i1 x0 x1)) (i1 x0 x1)) = x1)
  have e214 : ∀ (x0 x1 : M), (d3 x0 (i1 x1 x0)) = (d5 x1 (i1 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (i1 x1 x0))) (e212 x1 x0).symm) : (d3 x0 (i1 x1 x0)) = (d3 (d2 (d5 x1 (i1 x1 x0)) (i1 x1 x0)) (i1 x1 x0))).trans ((e42 (d5 x1 (i1 x1 x0)) (i1 x1 x0)) : (d3 (d2 (d5 x1 (i1 x1 x0)) (i1 x1 x0)) (i1 x1 x0)) = (d5 x1 (i1 x1 x0))))
  have e310 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d5 x1 x0) x0) (d5 x0 x2))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (op (d5 x1 x0) x0) h))) (e171 x2 x0).symm) : (op x0 (op (op (d5 x1 x0) x0) (d5 x0 x2))) = (op x0 (op (op (d5 x1 x0) x0) (op (op x2 x2) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (op h x0) (op (op x2 x2) x0)))) (e171 x0 x1).symm) : (op x0 (op (op (d5 x1 x0) x0) (op (op x2 x2) x0))) = (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x2 x2) x0))))).trans ((e14 x0 x1 x2) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op x2 x2) x0))) = x1))
  have e311 : ∀ (x0 x2 x3 : M), (op (op (d5 (op x0 x3) x0) x0) (d5 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (d5 h x0) x0) (d5 x0 x2)), (e310 x0 h x2)⟩) (op (op (d5 (op x0 x3) x0) x0) (d5 x0 x2)) x3 (e310 x0 (op x0 x3) x2)
  obtain ⟨d6, e312⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (op (d5 x0 x1) x1) (d5 x1 x0)) := ⟨fun x0 x1 => (op (op (d5 x0 x1) x1) (d5 x1 x0)), fun x0 x1 => rfl⟩
  have e314 : ∀ (x0 x1 : M), (op x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e312 x1 x0)) : (op x0 (d6 x1 x0)) = (op x0 (op (op (d5 x1 x0) x0) (d5 x0 x1)))).trans ((e310 x0 x1 x1) : (op x0 (op (op (d5 x1 x0) x0) (d5 x0 x1))) = x1))
  have e315 : ∀ (x0 x1 : M), (d6 (op x0 x1) x0) = x1 := fun x0 x1 => (((e312 (op x0 x1) x0) : (d6 (op x0 x1) x0) = (op (op (d5 (op x0 x1) x0) x0) (d5 x0 (op x0 x1)))).trans ((e311 x0 (op x0 x1) x1) : (op (op (d5 (op x0 x1) x0) x0) (d5 x0 (op x0 x1))) = x1))
  have e316 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1) x1) (d5 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (d5 x1 x2))) (e182 x1 x0).symm) : (op (op (d3 x0 x1) x1) (d5 x1 x2)) = (op (op (d5 (op x1 x0) x1) x1) (d5 x1 x2))).trans ((e311 x1 x2 x0) : (op (op (d5 (op x1 x0) x1) x1) (d5 x1 x2)) = x0))
  have e319 : ∀ (x0 x2 x3 : M), (d5 (op x0 (op (op x3 x0) (d5 x0 x2))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op h x0) (d5 x0 x2)))) (fun (h : M) => ⟨(d5 h x0), (e310 x0 h x2)⟩) (d5 (op x0 (op (op x3 x0) (d5 x0 x2))) x0) x3 (e310 x0 (op x0 (op (op x3 x0) (d5 x0 x2))) x2)
  have e320 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) (d5 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((e182 x1 (op (op x0 x1) (d5 x1 x2))).symm : (d3 (op (op x0 x1) (d5 x1 x2)) x1) = (d5 (op x1 (op (op x0 x1) (d5 x1 x2))) x1)).trans ((e319 x1 x2 x0) : (d5 (op x1 (op (op x0 x1) (d5 x1 x2))) x1) = x0))
  have e343 : ∀ (x0 x1 : M), (d4 x0 x1) = (d6 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e314 x0 x1).symm) : (d4 x0 x1) = (d4 x0 (op x0 (d6 x1 x0)))).trans ((e130 x0 (d6 x1 x0)) : (d4 x0 (op x0 (d6 x1 x0))) = (d6 x1 x0)))
  have e350 : ∀ (x0 x1 : M), (d6 (i1 x0 (d1 x0 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e26 x1 x0).symm) : (d6 (i1 x0 (d1 x0 x1)) x1) = (d6 (op x1 x1) x1)).trans ((e315 x1 x1) : (d6 (op x1 x1) x1) = x1))
  have e408 : ∀ (x0 x1 : M), (d3 (d5 (d5 x0 x1) x0) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x0)) (e179 x0 x0 (d5 x0 x1)).symm) : (d3 (d5 (d5 x0 x1) x0) x0) = (d3 (op (i1 x0 (d1 x0 x0)) (d5 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d3 (op h (d5 x0 x1)) x0)) (e26 x0 x0).symm) : (d3 (op (i1 x0 (d1 x0 x0)) (d5 x0 x1)) x0) = (d3 (op (op x0 x0) (d5 x0 x1)) x0))).trans ((e320 x0 x0 x1) : (d3 (op (op x0 x0) (d5 x0 x1)) x0) = x0))
  have e452 : ∀ (x0 x1 : M), (d5 (d5 x0 x1) x0) = (d2 x0 x0) := fun x0 x1 => (((e41 (d5 (d5 x0 x1) x0) x0).symm : (d5 (d5 x0 x1) x0) = (d2 (d3 (d5 (d5 x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e408 x0 x1)) : (d2 (d3 (d5 (d5 x0 x1) x0) x0) x0) = (d2 x0 x0)))
  have e465 : ∀ (x0 x1 : M), (d5 x0 x0) = (d5 x0 x1) := fun x0 x1 => ((((e183 x0).symm : (d5 x0 x0) = (d1 (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e452 x0 x1).symm) : (d1 (d2 x0 x0) x0) = (d1 (d5 (d5 x0 x1) x0) x0))).trans ((e164 (d5 x0 x1) x0) : (d1 (d5 (d5 x0 x1) x0) x0) = (d5 x0 x1)))
  have e480 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e465 x0 x1).symm) : (d1 (d5 x0 x1) x0) = (d1 (d5 x0 x0) x0)).trans ((e164 x0 x0) : (d1 (d5 x0 x0) x0) = x0))
  have e481 : ∀ (x0 x1 : M), (d1 (d5 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e465 x0 x1)) : (d1 (d5 x0 x0) x1) = (d1 (d5 x0 x1) x1)).trans ((e164 x0 x1) : (d1 (d5 x0 x1) x1) = x0))
  have e499 : ∀ (x0 x1 : M), (d1 (d3 x0 (i1 x1 x0)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e214 x0 x1)) : (d1 (d3 x0 (i1 x1 x0)) x1) = (d1 (d5 x1 (i1 x1 x0)) x1)).trans ((e480 x1 (i1 x1 x0)) : (d1 (d5 x1 (i1 x1 x0)) x1) = x1))
  have e504 : ∀ (x1 x2 : M), (d5 (d1 x2 x1) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(d5 h h), (e481 h x1)⟩) (d5 (d1 x2 x1) (d1 x2 x1)) x2 (e481 (d1 x2 x1) x1)
  have e505 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) (d1 x0 x1)) = x0 := fun x0 x1 => ((e504 x1 x0) : (d5 (d1 x0 x1) (d1 x0 x1)) = x0)
  have e506 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => (((((e26 x0 x0) : (op x0 x0) = (i1 x0 (d1 x0 x0))).trans ((e184 x0 x0).symm : (i1 x0 (d1 x0 x0)) = (i1 (d5 x0 x0) x0))).trans ((congrArg (fun (h : M) => (i1 (d5 x0 x0) h)) (e481 x0 x1).symm) : (i1 (d5 x0 x0) x0) = (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)))).trans ((e26 x1 (d5 x0 x0)).symm : (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) = (op x1 x1)))
  have e507 : ∀ (x0 x1 : M), (i1 (op x0 x0) x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (i1 h x1)) (e26 x0 x0)) : (i1 (op x0 x0) x1) = (i1 (i1 x0 (d1 x0 x0)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e184 x0 x0).symm) : (i1 (i1 x0 (d1 x0 x0)) x1) = (i1 (i1 (d5 x0 x0) x0) x1))).trans ((congrArg (fun (h : M) => (i1 (i1 (d5 x0 x0) h) x1)) (e481 x0 x1).symm) : (i1 (i1 (d5 x0 x0) x0) x1) = (i1 (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) x1))).trans ((e76 (d5 x0 x0) x1) : (i1 (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) x1) = x1))
  have e512 : ∀ (x0 x1 : M), (d6 (op x0 x0) x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d6 h x1)) (e26 x0 x0)) : (d6 (op x0 x0) x1) = (d6 (i1 x0 (d1 x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e184 x0 x0).symm) : (d6 (i1 x0 (d1 x0 x0)) x1) = (d6 (i1 (d5 x0 x0) x0) x1))).trans ((congrArg (fun (h : M) => (d6 (i1 (d5 x0 x0) h) x1)) (e481 x0 x1).symm) : (d6 (i1 (d5 x0 x0) x0) x1) = (d6 (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) x1))).trans ((e350 (d5 x0 x0) x1) : (d6 (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) x1) = x1))
  have e523 : ∀ (x0 x1 x2 : M), (d5 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e465 (d1 x0 x1) x2).symm : (d5 (d1 x0 x1) x2) = (d5 (d1 x0 x1) (d1 x0 x1))).trans ((e505 x0 x1) : (d5 (d1 x0 x1) (d1 x0 x1)) = x0))
  have e534 : ∀ (x0 x1 : M), (op x0 x0) = (d3 x1 x1) := fun x0 x1 => ((((e506 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e171 x1 (op x1 x1)) : (op (op x1 x1) (op x1 x1)) = (d5 (op x1 x1) x1))).trans ((e182 x1 x1) : (d5 (op x1 x1) x1) = (d3 x1 x1)))
  have e542 : ∀ (x0 x1 : M), (i1 (d3 x0 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 h x1)) (e182 x0 x0).symm) : (i1 (d3 x0 x0) x1) = (i1 (d5 (op x0 x0) x0) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e171 x0 (op x0 x0)).symm) : (i1 (d5 (op x0 x0) x0) x1) = (i1 (op (op x0 x0) (op x0 x0)) x1))).trans ((e507 (op x0 x0) x1) : (i1 (op (op x0 x0) (op x0 x0)) x1) = x1))
  have e548 : ∀ (x0 x1 : M), (d6 (d3 x0 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d6 h x1)) (e182 x0 x0).symm) : (d6 (d3 x0 x0) x1) = (d6 (d5 (op x0 x0) x0) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e171 x0 (op x0 x0)).symm) : (d6 (d5 (op x0 x0) x0) x1) = (d6 (op (op x0 x0) (op x0 x0)) x1))).trans ((e512 (op x0 x0) x1) : (d6 (op (op x0 x0) (op x0 x0)) x1) = x1))
  have e564 : ∀ (x0 x1 x2 : M), (d3 x0 (i1 (d1 x1 x2) x0)) = x1 := fun x0 x1 x2 => (((e214 x0 (d1 x1 x2)) : (d3 x0 (i1 (d1 x1 x2) x0)) = (d5 (d1 x1 x2) (i1 (d1 x1 x2) x0))).trans ((e523 x1 x2 (i1 (d1 x1 x2) x0)) : (d5 (d1 x1 x2) (i1 (d1 x1 x2) x0)) = x1))
  have e578 : ∀ (x0 x1 x2 : M), (op (d5 x0 x1) (d5 x0 x2)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h (d5 x0 x2))) (e171 x1 x0).symm) : (op (d5 x0 x1) (d5 x0 x2)) = (op (op (op x1 x1) x0) (d5 x0 x2))).trans ((congrArg (fun (h : M) => (op (op h x0) (d5 x0 x2))) (e534 x1 x0)) : (op (op (op x1 x1) x0) (d5 x0 x2)) = (op (op (d3 x0 x0) x0) (d5 x0 x2)))).trans ((e316 x0 x0 x2) : (op (op (d3 x0 x0) x0) (d5 x0 x2)) = x0))
  have e627 : ∀ (x0 : M), (op x0 x0) = (d3 x0 x0) := fun x0 => ((((((e499 x0 (op x0 x0)).symm : (op x0 x0) = (d1 (d3 x0 (i1 (op x0 x0) x0)) (op x0 x0))).trans ((e146 (d3 x0 (i1 (op x0 x0) x0)) x0) : (d1 (d3 x0 (i1 (op x0 x0) x0)) (op x0 x0)) = (d4 (d3 x0 x0) (d3 x0 (i1 (op x0 x0) x0))))).trans ((congrArg (fun (h : M) => (d4 (d3 x0 x0) (d3 x0 h))) (e507 x0 x0)) : (d4 (d3 x0 x0) (d3 x0 (i1 (op x0 x0) x0))) = (d4 (d3 x0 x0) (d3 x0 x0)))).trans ((e343 (d3 x0 x0) (d3 x0 x0)) : (d4 (d3 x0 x0) (d3 x0 x0)) = (d6 (d3 x0 x0) (d3 x0 x0)))).trans ((e548 x0 (d3 x0 x0)) : (d6 (d3 x0 x0) (d3 x0 x0)) = (d3 x0 x0)))
  have e767 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0 x0) := fun x0 x1 => (((((e578 (d1 x0 x1) x0 x0).symm : (d1 x0 x1) = (op (d5 (d1 x0 x1) x0) (d5 (d1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op h (d5 (d1 x0 x1) x0))) (e523 x0 x1 x0)) : (op (d5 (d1 x0 x1) x0) (d5 (d1 x0 x1) x0)) = (op x0 (d5 (d1 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e523 x0 x1 x0)) : (op x0 (d5 (d1 x0 x1) x0)) = (op x0 x0))).trans ((e627 x0) : (op x0 x0) = (d3 x0 x0)))
  have e785 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 x0 h)) (e542 x1 x0).symm) : (d3 x0 x0) = (d3 x0 (i1 (d3 x1 x1) x0))).trans ((congrArg (fun (h : M) => (d3 x0 (i1 h x0))) (e767 x1 x0).symm) : (d3 x0 (i1 (d3 x1 x1) x0)) = (d3 x0 (i1 (d1 x1 x0) x0)))).trans ((e564 x0 x1 x0) : (d3 x0 (i1 (d1 x1 x0) x0)) = x1))
  intro ua ub
  exact (e785 ua ua).symm.trans (e785 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x2) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x2)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x2)) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x1)) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x1)) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 c900)) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 c900)) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c900 c900)) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 (op c900 c900)) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 (op c900 c900)) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x1)) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x1)) (op x0 x2)) x0) (op x0 x0)) = x2)
  have e5 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x1 x1)) (op x0 (op x3 (op x0 x0)))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x1 x1)) (op x0 h)) x0), (e4 x0 x1 h)⟩) (op (op (op x0 (op x1 x1)) (op x0 (op x3 (op x0 x0)))) x0) x3 (e4 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 x0)) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x0)) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x0 x0)) (op x1 x0)) x1) (op x1 x1))).trans ((e4 x1 x0 x0) : (op (op (op (op x1 (op x0 x0)) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e10 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e9 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x1)) (op x0 (op x2 (op x0 x0)))) x0) = x2 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (op (op (op x0 (op x1 x1)) (op x0 (op x2 (op x0 x0)))) x0) = x2)
  have e15 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x1)) (op x0 (op (op x3 x0) (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op x1 x1)) (op x0 h)), (e4 x0 x1 h)⟩) (op (op x0 (op x1 x1)) (op x0 (op (op x3 x0) (op x0 x0)))) x3 (e4 x0 x1 (op (op x3 x0) (op x0 x0)))
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e16 x1 x0).symm : (op (op x0 (op x1 x1)) (op x0 x1)) = (d2 x1 x0))
  have e18 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e16 x0 x1)) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (op (op (op (op x1 (op x0 x0)) (op x1 x0)) x1) (op x1 x1))).trans ((e4 x1 x0 x0) : (op (op (op (op x1 (op x0 x0)) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e19 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((e16 (op (op x0 x1) (op x1 x1)) x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = (op (op x1 (op (op (op x0 x1) (op x1 x1)) (op (op x0 x1) (op x1 x1)))) (op x1 (op (op x0 x1) (op x1 x1))))).trans ((e15 x1 (op (op x0 x1) (op x1 x1)) x0) : (op (op x1 (op (op (op x0 x1) (op x1 x1)) (op (op x0 x1) (op x1 x1)))) (op x1 (op (op x0 x1) (op x1 x1)))) = x0))
  have e26 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e31 : ∀ (x1 x2 : M), (op (d2 (op x2 (op x1 x1)) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e18 h x1)⟩) (op (d2 (op x2 (op x1 x1)) x1) x1) x2 (e18 (op x2 (op x1 x1)) x1)
  have e32 : ∀ (x0 x1 : M), (op (d2 (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => ((e31 x1 x0) : (op (d2 (op x0 (op x1 x1)) x1) x1) = x0)
  have e37 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e13 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e18 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) (op x1 x1)) x1) = (d1 x0 x1)))
  have e38 : ∀ (x1 x2 : M), (op (op (d2 x2 x1) x1) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 x1)), (e19 h x1)⟩) (op (op (d2 x2 x1) x1) (op x1 x1)) x2 (e19 (d2 x2 x1) x1)
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e39 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e41 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e39 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x1) (op x1 x1)) x1)).trans ((e19 x0 x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e39 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op (d2 x0 x1) x1) (op x1 x1))).trans ((e38 x1 x0) : (op (op (d2 x0 x1) x1) (op x1 x1)) = x0))
  have e54 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e40 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e13 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e55 : ∀ (x0 x1 : M), (d1 (op x0 (d3 x1 x1)) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) (op x1 x1))) (e40 x1 x1).symm) : (d1 (op x0 (d3 x1 x1)) (op x1 x1)) = (d1 (op x0 (op (op x1 x1) (op x1 x1))) (op x1 x1))).trans ((e13 x0 (op x1 x1)) : (d1 (op x0 (op (op x1 x1) (op x1 x1))) (op x1 x1)) = x0))
  have e62 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 (d2 x0 x0) x0) := fun x0 => (((e13 (op x0 (op x0 x0)) x0).symm : (op x0 (op x0 x0)) = (d1 (op (op x0 (op x0 x0)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e17 x0 x0)) : (d1 (op (op x0 (op x0 x0)) (op x0 x0)) x0) = (d1 (d2 x0 x0) x0)))
  have e69 : ∀ (x0 x1 : M), (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (op x0 (op x1 x1)) x1))) (e32 x0 x1).symm) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1))).trans ((e6 (d2 (op x0 (op x1 x1)) x1) x1) : (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e76 : ∀ (x0 x1 : M), (i1 (i1 x0 (d1 x0 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e26 x1 x0).symm) : (i1 (i1 x0 (d1 x0 x1)) x1) = (i1 (op x1 x1) x1)).trans ((e6 x1 x1) : (i1 (op x1 x1) x1) = x1))
  have e77 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e26 x1 x2).symm) : (op (d1 x0 x1) (i1 x2 (d1 x2 x1))) = (op (d1 x0 x1) (op x1 x1))).trans ((e12 x0 x1) : (op (d1 x0 x1) (op x1 x1)) = x0))
  have e79 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e26 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e13 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  have e88 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x1))) (e37 x0 x1).symm) : (i1 (d1 x0 x1) (d2 x0 x1)) = (i1 (op (d2 x0 x1) x1) (d2 x0 x1))).trans ((e6 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) (d2 x0 x1)) = x1))
  have e111 : ∀ (x0 : M), (d1 (d1 (d2 x0 x0) x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e62 x0).symm) : (d1 (d1 (d2 x0 x0) x0) x0) = (d1 (op x0 (op x0 x0)) x0)).trans ((e13 x0 x0) : (d1 (op x0 (op x0 x0)) x0) = x0))
  have e119 : ∀ (x0 x2 : M), (d2 (op x0 (op (i1 x0 x2) (i1 x0 x2))) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (op x0 (op h h)) h), (e69 x0 h)⟩) (d2 (op x0 (op (i1 x0 x2) (i1 x0 x2))) (i1 x0 x2)) x2 (e69 x0 (i1 x0 x2))
  obtain ⟨d4, e120⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (d2 (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e122 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e120 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d2 (op x0 (op x1 x1)) x1))).trans ((e69 x0 x1) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e123 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e120 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (d2 (op x0 (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1))).trans ((e119 x0 x1) : (d2 (op x0 (op (i1 x0 x1) (i1 x0 x1))) (i1 x0 x1)) = x1))
  have e128 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e122 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i1 x1 (d4 x0 x1)))).trans ((e5 (d4 x0 x1) x1) : (op (d4 x0 x1) (i1 x1 (d4 x0 x1))) = x1))
  have e130 : ∀ (x0 x1 : M), (d4 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x1 x0))) (e6 x1 x0).symm) : (d4 x0 (op x1 x0)) = (d4 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e123 (op x1 x0) x1) : (d4 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e146 : ∀ (x0 x1 : M), (d1 x0 (op x1 x1)) = (d4 (d3 x1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e128 (d3 x1 x1) x0).symm) : (d1 x0 (op x1 x1)) = (d1 (op (d4 (d3 x1 x1) x0) (d3 x1 x1)) (op x1 x1))).trans ((e55 (d4 (d3 x1 x1) x0) x1) : (d1 (op (d4 (d3 x1 x1) x0) (d3 x1 x1)) (op x1 x1)) = (d4 (d3 x1 x1) x0)))
  have e161 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e79 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e79 (d1 x3 x2) x1 x2)
  obtain ⟨d5, e162⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e163 : ∀ (x0 x1 : M), (op x0 (i1 x0 (d1 x0 x1))) = (d5 x0 x1) := fun x0 x1 => ((e162 x0 x1).symm : (op x0 (i1 x0 (d1 x0 x1))) = (d5 x0 x1))
  have e164 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e162 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e79 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e165 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e162 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e161 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e171 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e164 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d5 x0 x1) x1) (op x1 x1))).trans ((e12 (d5 x0 x1) x1) : (op (d1 (d5 x0 x1) x1) (op x1 x1)) = (d5 x0 x1)))
  have e174 : ∀ (x0 x1 : M), (i1 x0 (d2 (d5 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (d5 x0 x1) x1))) (e164 x0 x1).symm) : (i1 x0 (d2 (d5 x0 x1) x1)) = (i1 (d1 (d5 x0 x1) x1) (d2 (d5 x0 x1) x1))).trans ((e88 (d5 x0 x1) x1) : (i1 (d1 (d5 x0 x1) x1) (d2 (d5 x0 x1) x1)) = x1))
  have e178 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (d1 x1 x2))) = (d5 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (d1 x1 x2)))) (e164 x0 x2).symm) : (op x0 (i1 x1 (d1 x1 x2))) = (op (d1 (d5 x0 x2) x2) (i1 x1 (d1 x1 x2)))).trans ((e77 (d5 x0 x2) x2 x1) : (op (d1 (d5 x0 x2) x2) (i1 x1 (d1 x1 x2))) = (d5 x0 x2)))
  have e182 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e54 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d1 (d3 x0 x1) x1) x1)).trans ((e165 (d3 x0 x1) x1) : (d5 (d1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e183 : ∀ (x0 : M), (d1 (d2 x0 x0) x0) = (d5 x0 x0) := fun x0 => (((e165 (d1 (d2 x0 x0) x0) x0).symm : (d1 (d2 x0 x0) x0) = (d5 (d1 (d1 (d2 x0 x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e111 x0)) : (d5 (d1 (d1 (d2 x0 x0) x0) x0) x0) = (d5 x0 x0)))
  have e184 : ∀ (x0 x1 : M), (i1 (d5 x0 x1) x0) = (i1 x0 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e163 x0 x1).symm) : (i1 (d5 x0 x1) x0) = (i1 (op x0 (i1 x0 (d1 x0 x1))) x0)).trans ((e6 x0 (i1 x0 (d1 x0 x1))) : (i1 (op x0 (i1 x0 (d1 x0 x1))) x0) = (i1 x0 (d1 x0 x1))))
  have e211 : ∀ (x0 x2 : M), (d2 (d5 x0 (i1 x0 x2)) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (d5 x0 h) h), (e174 x0 h)⟩) (d2 (d5 x0 (i1 x0 x2)) (i1 x0 x2)) x2 (e174 x0 (i1 x0 x2))
  have e212 : ∀ (x0 x1 : M), (d2 (d5 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => ((e211 x0 x1) : (d2 (d5 x0 (i1 x0 x1)) (i1 x0 x1)) = x1)
  have e214 : ∀ (x0 x1 : M), (d3 x0 (i1 x1 x0)) = (d5 x1 (i1 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (i1 x1 x0))) (e212 x1 x0).symm) : (d3 x0 (i1 x1 x0)) = (d3 (d2 (d5 x1 (i1 x1 x0)) (i1 x1 x0)) (i1 x1 x0))).trans ((e42 (d5 x1 (i1 x1 x0)) (i1 x1 x0)) : (d3 (d2 (d5 x1 (i1 x1 x0)) (i1 x1 x0)) (i1 x1 x0)) = (d5 x1 (i1 x1 x0))))
  have e309 : ∀ (x0 x1 x2 : M), (op (op (d5 x0 x1) (op x0 (d5 x2 x0))) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d5 x0 x1) (op x0 h)) x0)) (e171 x2 x0).symm) : (op (op (d5 x0 x1) (op x0 (d5 x2 x0))) x0) = (op (op (d5 x0 x1) (op x0 (op x2 (op x0 x0)))) x0)).trans ((congrArg (fun (h : M) => (op (op h (op x0 (op x2 (op x0 x0)))) x0)) (e171 x0 x1).symm) : (op (op (d5 x0 x1) (op x0 (op x2 (op x0 x0)))) x0) = (op (op (op x0 (op x1 x1)) (op x0 (op x2 (op x0 x0)))) x0))).trans ((e14 x0 x1 x2) : (op (op (op x0 (op x1 x1)) (op x0 (op x2 (op x0 x0)))) x0) = x2))
  have e310 : ∀ (x0 x1 x3 : M), (op (d5 x0 x1) (op x0 (d5 (op x3 x0) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (d5 x0 x1) (op x0 (d5 h x0))), (e309 x0 x1 h)⟩) (op (d5 x0 x1) (op x0 (d5 (op x3 x0) x0))) x3 (e309 x0 x1 (op x3 x0))
  obtain ⟨d6, e311⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (d5 x1 x0) (op x1 (d5 x0 x1))) := ⟨fun x0 x1 => (op (d5 x1 x0) (op x1 (d5 x0 x1))), fun x0 x1 => rfl⟩
  have e313 : ∀ (x0 x1 : M), (op (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e311 x0 x1)) : (op (d6 x0 x1) x1) = (op (op (d5 x1 x0) (op x1 (d5 x0 x1))) x1)).trans ((e309 x1 x0 x0) : (op (op (d5 x1 x0) (op x1 (d5 x0 x1))) x1) = x0))
  have e314 : ∀ (x0 x1 : M), (d6 (op x0 x1) x1) = x0 := fun x0 x1 => (((e311 (op x0 x1) x1) : (d6 (op x0 x1) x1) = (op (d5 x1 (op x0 x1)) (op x1 (d5 (op x0 x1) x1)))).trans ((e310 x1 (op x0 x1) x0) : (op (d5 x1 (op x0 x1)) (op x1 (d5 (op x0 x1) x1))) = x0))
  have e315 : ∀ (x0 x1 x2 : M), (op (d5 x0 x1) (op x0 (d3 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d5 x0 x1) (op x0 h))) (e182 x2 x0).symm) : (op (d5 x0 x1) (op x0 (d3 x2 x0))) = (op (d5 x0 x1) (op x0 (d5 (op x2 x0) x0)))).trans ((e310 x0 x1 x2) : (op (d5 x0 x1) (op x0 (d5 (op x2 x0) x0))) = x2))
  have e318 : ∀ (x0 x1 x3 : M), (d5 (op (op (d5 x0 x1) (op x0 x3)) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (d5 x0 x1) (op x0 h)) x0)) (fun (h : M) => ⟨(d5 h x0), (e309 x0 x1 h)⟩) (d5 (op (op (d5 x0 x1) (op x0 x3)) x0) x0) x3 (e309 x0 x1 (op (op (d5 x0 x1) (op x0 x3)) x0))
  have e319 : ∀ (x0 x1 x2 : M), (d3 (op (d5 x0 x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((e182 (op (d5 x0 x1) (op x0 x2)) x0).symm : (d3 (op (d5 x0 x1) (op x0 x2)) x0) = (d5 (op (op (d5 x0 x1) (op x0 x2)) x0) x0)).trans ((e318 x0 x1 x2) : (d5 (op (op (d5 x0 x1) (op x0 x2)) x0) x0) = x2))
  have e342 : ∀ (x0 x1 : M), (d4 x0 x1) = (d6 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e313 x1 x0).symm) : (d4 x0 x1) = (d4 x0 (op (d6 x1 x0) x0))).trans ((e130 x0 (d6 x1 x0)) : (d4 x0 (op (d6 x1 x0) x0)) = (d6 x1 x0)))
  have e349 : ∀ (x0 x1 : M), (d6 (i1 x0 (d1 x0 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e26 x1 x0).symm) : (d6 (i1 x0 (d1 x0 x1)) x1) = (d6 (op x1 x1) x1)).trans ((e314 x1 x1) : (d6 (op x1 x1) x1) = x1))
  have e407 : ∀ (x0 x1 : M), (d3 (d5 (d5 x0 x1) x0) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x0)) (e178 (d5 x0 x1) x0 x0).symm) : (d3 (d5 (d5 x0 x1) x0) x0) = (d3 (op (d5 x0 x1) (i1 x0 (d1 x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d3 (op (d5 x0 x1) h) x0)) (e26 x0 x0).symm) : (d3 (op (d5 x0 x1) (i1 x0 (d1 x0 x0))) x0) = (d3 (op (d5 x0 x1) (op x0 x0)) x0))).trans ((e319 x0 x1 x0) : (d3 (op (d5 x0 x1) (op x0 x0)) x0) = x0))
  have e451 : ∀ (x0 x1 : M), (d5 (d5 x0 x1) x0) = (d2 x0 x0) := fun x0 x1 => (((e41 (d5 (d5 x0 x1) x0) x0).symm : (d5 (d5 x0 x1) x0) = (d2 (d3 (d5 (d5 x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e407 x0 x1)) : (d2 (d3 (d5 (d5 x0 x1) x0) x0) x0) = (d2 x0 x0)))
  have e464 : ∀ (x0 x1 : M), (d5 x0 x0) = (d5 x0 x1) := fun x0 x1 => ((((e183 x0).symm : (d5 x0 x0) = (d1 (d2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e451 x0 x1).symm) : (d1 (d2 x0 x0) x0) = (d1 (d5 (d5 x0 x1) x0) x0))).trans ((e164 (d5 x0 x1) x0) : (d1 (d5 (d5 x0 x1) x0) x0) = (d5 x0 x1)))
  have e479 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e464 x0 x1).symm) : (d1 (d5 x0 x1) x0) = (d1 (d5 x0 x0) x0)).trans ((e164 x0 x0) : (d1 (d5 x0 x0) x0) = x0))
  have e480 : ∀ (x0 x1 : M), (d1 (d5 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e464 x0 x1)) : (d1 (d5 x0 x0) x1) = (d1 (d5 x0 x1) x1)).trans ((e164 x0 x1) : (d1 (d5 x0 x1) x1) = x0))
  have e498 : ∀ (x0 x1 : M), (d1 (d3 x0 (i1 x1 x0)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e214 x0 x1)) : (d1 (d3 x0 (i1 x1 x0)) x1) = (d1 (d5 x1 (i1 x1 x0)) x1)).trans ((e479 x1 (i1 x1 x0)) : (d1 (d5 x1 (i1 x1 x0)) x1) = x1))
  have e503 : ∀ (x1 x2 : M), (d5 (d1 x2 x1) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(d5 h h), (e480 h x1)⟩) (d5 (d1 x2 x1) (d1 x2 x1)) x2 (e480 (d1 x2 x1) x1)
  have e504 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) (d1 x0 x1)) = x0 := fun x0 x1 => ((e503 x1 x0) : (d5 (d1 x0 x1) (d1 x0 x1)) = x0)
  have e505 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => (((((e26 x0 x0) : (op x0 x0) = (i1 x0 (d1 x0 x0))).trans ((e184 x0 x0).symm : (i1 x0 (d1 x0 x0)) = (i1 (d5 x0 x0) x0))).trans ((congrArg (fun (h : M) => (i1 (d5 x0 x0) h)) (e480 x0 x1).symm) : (i1 (d5 x0 x0) x0) = (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)))).trans ((e26 x1 (d5 x0 x0)).symm : (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) = (op x1 x1)))
  have e506 : ∀ (x0 x1 : M), (i1 (op x0 x0) x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (i1 h x1)) (e26 x0 x0)) : (i1 (op x0 x0) x1) = (i1 (i1 x0 (d1 x0 x0)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e184 x0 x0).symm) : (i1 (i1 x0 (d1 x0 x0)) x1) = (i1 (i1 (d5 x0 x0) x0) x1))).trans ((congrArg (fun (h : M) => (i1 (i1 (d5 x0 x0) h) x1)) (e480 x0 x1).symm) : (i1 (i1 (d5 x0 x0) x0) x1) = (i1 (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) x1))).trans ((e76 (d5 x0 x0) x1) : (i1 (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) x1) = x1))
  have e511 : ∀ (x0 x1 : M), (d6 (op x0 x0) x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d6 h x1)) (e26 x0 x0)) : (d6 (op x0 x0) x1) = (d6 (i1 x0 (d1 x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e184 x0 x0).symm) : (d6 (i1 x0 (d1 x0 x0)) x1) = (d6 (i1 (d5 x0 x0) x0) x1))).trans ((congrArg (fun (h : M) => (d6 (i1 (d5 x0 x0) h) x1)) (e480 x0 x1).symm) : (d6 (i1 (d5 x0 x0) x0) x1) = (d6 (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) x1))).trans ((e349 (d5 x0 x0) x1) : (d6 (i1 (d5 x0 x0) (d1 (d5 x0 x0) x1)) x1) = x1))
  have e522 : ∀ (x0 x1 x2 : M), (d5 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e464 (d1 x0 x1) x2).symm : (d5 (d1 x0 x1) x2) = (d5 (d1 x0 x1) (d1 x0 x1))).trans ((e504 x0 x1) : (d5 (d1 x0 x1) (d1 x0 x1)) = x0))
  have e533 : ∀ (x0 x1 : M), (op x0 x0) = (d3 x1 x1) := fun x0 x1 => ((((e505 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e171 (op x1 x1) x1) : (op (op x1 x1) (op x1 x1)) = (d5 (op x1 x1) x1))).trans ((e182 x1 x1) : (d5 (op x1 x1) x1) = (d3 x1 x1)))
  have e541 : ∀ (x0 x1 : M), (i1 (d3 x0 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 h x1)) (e182 x0 x0).symm) : (i1 (d3 x0 x0) x1) = (i1 (d5 (op x0 x0) x0) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e171 (op x0 x0) x0).symm) : (i1 (d5 (op x0 x0) x0) x1) = (i1 (op (op x0 x0) (op x0 x0)) x1))).trans ((e506 (op x0 x0) x1) : (i1 (op (op x0 x0) (op x0 x0)) x1) = x1))
  have e547 : ∀ (x0 x1 : M), (d6 (d3 x0 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d6 h x1)) (e182 x0 x0).symm) : (d6 (d3 x0 x0) x1) = (d6 (d5 (op x0 x0) x0) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e171 (op x0 x0) x0).symm) : (d6 (d5 (op x0 x0) x0) x1) = (d6 (op (op x0 x0) (op x0 x0)) x1))).trans ((e511 (op x0 x0) x1) : (d6 (op (op x0 x0) (op x0 x0)) x1) = x1))
  have e563 : ∀ (x0 x1 x2 : M), (d3 x0 (i1 (d1 x1 x2) x0)) = x1 := fun x0 x1 x2 => (((e214 x0 (d1 x1 x2)) : (d3 x0 (i1 (d1 x1 x2) x0)) = (d5 (d1 x1 x2) (i1 (d1 x1 x2) x0))).trans ((e522 x1 x2 (i1 (d1 x1 x2) x0)) : (d5 (d1 x1 x2) (i1 (d1 x1 x2) x0)) = x1))
  have e577 : ∀ (x0 x1 x2 : M), (op (d5 x0 x1) (d5 x0 x2)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e171 x0 x2).symm) : (op (d5 x0 x1) (d5 x0 x2)) = (op (d5 x0 x1) (op x0 (op x2 x2)))).trans ((congrArg (fun (h : M) => (op (d5 x0 x1) (op x0 h))) (e533 x2 x0)) : (op (d5 x0 x1) (op x0 (op x2 x2))) = (op (d5 x0 x1) (op x0 (d3 x0 x0))))).trans ((e315 x0 x1 x0) : (op (d5 x0 x1) (op x0 (d3 x0 x0))) = x0))
  have e626 : ∀ (x0 : M), (op x0 x0) = (d3 x0 x0) := fun x0 => ((((((e498 x0 (op x0 x0)).symm : (op x0 x0) = (d1 (d3 x0 (i1 (op x0 x0) x0)) (op x0 x0))).trans ((e146 (d3 x0 (i1 (op x0 x0) x0)) x0) : (d1 (d3 x0 (i1 (op x0 x0) x0)) (op x0 x0)) = (d4 (d3 x0 x0) (d3 x0 (i1 (op x0 x0) x0))))).trans ((congrArg (fun (h : M) => (d4 (d3 x0 x0) (d3 x0 h))) (e506 x0 x0)) : (d4 (d3 x0 x0) (d3 x0 (i1 (op x0 x0) x0))) = (d4 (d3 x0 x0) (d3 x0 x0)))).trans ((e342 (d3 x0 x0) (d3 x0 x0)) : (d4 (d3 x0 x0) (d3 x0 x0)) = (d6 (d3 x0 x0) (d3 x0 x0)))).trans ((e547 x0 (d3 x0 x0)) : (d6 (d3 x0 x0) (d3 x0 x0)) = (d3 x0 x0)))
  have e766 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0 x0) := fun x0 x1 => (((((e577 (d1 x0 x1) x0 x0).symm : (d1 x0 x1) = (op (d5 (d1 x0 x1) x0) (d5 (d1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op h (d5 (d1 x0 x1) x0))) (e522 x0 x1 x0)) : (op (d5 (d1 x0 x1) x0) (d5 (d1 x0 x1) x0)) = (op x0 (d5 (d1 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e522 x0 x1 x0)) : (op x0 (d5 (d1 x0 x1) x0)) = (op x0 x0))).trans ((e626 x0) : (op x0 x0) = (d3 x0 x0)))
  have e784 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 x0 h)) (e541 x1 x0).symm) : (d3 x0 x0) = (d3 x0 (i1 (d3 x1 x1) x0))).trans ((congrArg (fun (h : M) => (d3 x0 (i1 h x0))) (e766 x1 x0).symm) : (d3 x0 (i1 (d3 x1 x1) x0)) = (d3 x0 (i1 (d1 x1 x0) x0)))).trans ((e563 x0 x1 x0) : (d3 x0 (i1 (d1 x1 x0) x0)) = x1))
  intro ua ub
  exact (e784 ua ua).symm.trans (e784 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x2)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

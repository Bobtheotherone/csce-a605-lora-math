import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 x0)))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op c900 c900) (op c900 (op (op c900 (op c910 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op c900 (op h (op c900 c900))))) s2_4) : (op (op c900 c900) (op c900 (op (op c900 (op c910 c900)) (op c900 c900)))) = (op (op c900 c900) (op c900 (op (op c901 (op c910 c901)) (op c900 c900)))))).trans ((s2_3 c900 c901 c910) : (op (op c900 c900) (op c900 (op (op c901 (op c910 c901)) (op c900 c900)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 x0)))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x0 x0) x3) (op x2 (op (op x0 x0) x3))) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (op h (op x2 h)) (op x0 x0))), (e4 x0 h x2)⟩) (op x0 (op (op (op (op x0 x0) x3) (op x2 (op (op x0 x0) x3))) (op x0 x0))) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op x0 x0)) (op x1 x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 (op x0 x0)) (op x1 x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op x0 (op (op x1 (op x1 x1)) (op x0 x0))))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op x1 (op x1 x1)) (op x0 x0)))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op x0 (op (op (op (op x0 x0) x1) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) (op x0 x0)))).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op x0 (op (op (op (op x0 x0) x1) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) (op x0 x0))) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) (op x0 x3)) (op x2 (op (op x0 x0) (op x0 x3)))) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(op (op h (op x2 h)) (op x0 x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 x0) (op x0 x3)) (op x2 (op (op x0 x0) (op x0 x3)))) (op x0 x0)) x3 (e4 x0 (op (op x0 x0) (op x0 x3)) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x0)) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (op x1 x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((e16 (op (op x0 x0) (op x0 x1)) x0) : (d2 (op (op x0 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) (op x0 x1)) (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)))) (op x0 x0))).trans ((e15 x0 (op (op x0 x0) (op x0 x1)) x1) : (op (op (op (op x0 x0) (op x0 x1)) (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)))) (op x0 x0)) = x1))
  have e28 : ∀ (x0 x1 : M), (i1 (op (d1 x0 x1) x0) (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (d1 x0 x1) h) (op x1 x1))) (e12 x1 x0).symm) : (i1 (op (d1 x0 x1) x0) (op x1 x1)) = (i1 (op (d1 x0 x1) (op (op x1 x1) (d1 x0 x1))) (op x1 x1))).trans ((e6 (d1 x0 x1) (op x1 x1)) : (i1 (op (d1 x0 x1) (op (op x1 x1) (d1 x0 x1))) (op x1 x1)) = (d1 x0 x1)))
  have e38 : ∀ (x0 x2 : M), (op (op x0 x0) (op x0 (d2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op x0 h)), (e19 x0 h)⟩) (op (op x0 x0) (op x0 (d2 x2 x0))) x2 (e19 x0 (d2 x2 x0))
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d3 x1 x0))
  have e41 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e39 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e19 x1 x0) : (d2 (op (op x1 x1) (op x1 x0)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e39 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op x1 x1) (op x1 (d2 x0 x1)))).trans ((e38 x1 x0) : (op (op x1 x1) (op x1 (d2 x0 x1))) = x0))
  have e44 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 x2)) = (d2 x0 x2) := fun x0 x1 x2 => (((e19 x2 (op (op x0 (op x1 x0)) (op x2 x2))).symm : (op (op x0 (op x1 x0)) (op x2 x2)) = (d2 (op (op x2 x2) (op x2 (op (op x0 (op x1 x0)) (op x2 x2)))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e4 x2 x0 x1)) : (d2 (op (op x2 x2) (op x2 (op (op x0 (op x1 x0)) (op x2 x2)))) x2) = (d2 x0 x2)))
  have e50 : ∀ (x0 : M), (i1 (d3 (op x0 x0) x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e40 x0 (op x0 x0)).symm) : (i1 (d3 (op x0 x0) x0) x0) = (i1 (op (op x0 x0) (op x0 (op x0 x0))) x0)).trans ((e6 (op x0 x0) x0) : (i1 (op (op x0 x0) (op x0 (op x0 x0))) x0) = (op x0 x0)))
  have e55 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e40 x1 x0).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x1 x1) (op x1 x0)) x1)).trans ((e13 x1 (op x1 x0)) : (d1 (op (op x1 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e81 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (d2 (i1 x0 x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e5 x0 x2).symm) : (op x0 (op x1 x1)) = (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (op x1 x1))).trans ((e44 (i1 x0 x2) x2 x1) : (op (op (i1 x0 x2) (op x2 (i1 x0 x2))) (op x1 x1)) = (d2 (i1 x0 x2) x1)))
  have e97 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (d3 (op x0 (op x2 x2)) x2) := fun x0 x1 x2 => (((e42 (i1 x0 x1) x2).symm : (i1 x0 x1) = (d3 (d2 (i1 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e81 x0 x2 x1).symm) : (d3 (d2 (i1 x0 x1) x2) x2) = (d3 (op x0 (op x2 x2)) x2)))
  have e124 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => ((((e97 (op x0 (op x1 x0)) x2 x0) : (i1 (op x0 (op x1 x0)) x2) = (d3 (op (op x0 (op x1 x0)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e44 x0 x1 x0)) : (d3 (op (op x0 (op x1 x0)) (op x0 x0)) x0) = (d3 (d2 x0 x0) x0))).trans ((e42 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e135 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2) (op x1 (i1 x3 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op h (op x1 h)), (e124 h x1 x2)⟩) (op (i1 x3 x2) (op x1 (i1 x3 x2))) x3 (e124 (i1 x3 x2) x1 x2)
  obtain ⟨d4, e136⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e138 : ∀ (x0 x1 : M), (i1 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e136 x0)) : (i1 (d4 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e124 x0 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e139 : ∀ (x0 x1 : M), (d4 (i1 x0 x1)) = x0 := fun x0 x1 => (((e136 (i1 x0 x1)) : (d4 (i1 x0 x1)) = (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e135 (i1 x0 x1) x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1))) = x0))
  have e150 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d4 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e138 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (i1 (d4 x0) x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 (i1 (d4 x0) x1)))) (e138 x0 x1).symm) : (op x0 (op x1 (i1 (d4 x0) x1))) = (op (i1 (d4 x0) x1) (op x1 (i1 (d4 x0) x1))))).trans ((e5 (d4 x0) x1) : (op (i1 (d4 x0) x1) (op x1 (i1 (d4 x0) x1))) = (d4 x0)))
  have e151 : ∀ (x0 x1 : M), (op (d4 x0) (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((e81 (d4 x0) x1 x0) : (op (d4 x0) (op x1 x1)) = (d2 (i1 (d4 x0) x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e138 x0 x0)) : (d2 (i1 (d4 x0) x0) x1) = (d2 x0 x1)))
  have e155 : ∀ (x0 : M), (d3 (op x0 x0) x0) = (d4 (op x0 x0)) := fun x0 => (((e139 (d3 (op x0 x0) x0) x0).symm : (d3 (op x0 x0) x0) = (d4 (i1 (d3 (op x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e50 x0)) : (d4 (i1 (d3 (op x0 x0) x0) x0)) = (d4 (op x0 x0))))
  have e156 : ∀ (x0 x1 : M), (op (d1 x0 x1) x0) = (d4 (d1 x0 x1)) := fun x0 x1 => (((e139 (op (d1 x0 x1) x0) (op x1 x1)).symm : (op (d1 x0 x1) x0) = (d4 (i1 (op (d1 x0 x1) x0) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d4 h)) (e28 x0 x1)) : (d4 (i1 (op (d1 x0 x1) x0) (op x1 x1))) = (d4 (d1 x0 x1))))
  have e208 : ∀ (x0 : M), (d1 (d4 (op x0 x0)) x0) = (d4 x0) := fun x0 => ((((congrArg (fun (h : M) => (d1 h x0)) (e155 x0).symm) : (d1 (d4 (op x0 x0)) x0) = (d1 (d3 (op x0 x0) x0) x0)).trans ((e55 (op x0 x0) x0) : (d1 (d3 (op x0 x0) x0) x0) = (op x0 (op x0 x0)))).trans ((e150 x0 x0) : (op x0 (op x0 x0)) = (d4 x0)))
  have e218 : ∀ (x0 x1 : M), (op x0 (d4 (d1 x0 x1))) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e156 x0 x1).symm) : (op x0 (d4 (d1 x0 x1))) = (op x0 (op (d1 x0 x1) x0))).trans ((e150 x0 (d1 x0 x1)) : (op x0 (op (d1 x0 x1) x0)) = (d4 x0)))
  have e221 : ∀ (x0 x1 : M), (d4 (d1 (op x0 x0) x1)) = (d4 x0) := fun x0 x1 => ((((e13 x0 (d4 (d1 (op x0 x0) x1))).symm : (d4 (d1 (op x0 x0) x1)) = (d1 (op (op x0 x0) (d4 (d1 (op x0 x0) x1))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e218 (op x0 x0) x1)) : (d1 (op (op x0 x0) (d4 (d1 (op x0 x0) x1))) x0) = (d1 (d4 (op x0 x0)) x0))).trans ((e208 x0) : (d1 (d4 (op x0 x0)) x0) = (d4 x0)))
  have e230 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => ((((e138 (d1 (op x0 x0) x1) x0).symm : (d1 (op x0 x0) x1) = (i1 (d4 (d1 (op x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e221 x0 x1)) : (i1 (d4 (d1 (op x0 x0) x1)) x0) = (i1 (d4 x0) x0))).trans ((e138 x0 x0) : (i1 (d4 x0) x0) = x0))
  have e235 : ∀ (x1 x2 : M), (op (d1 x2 x1) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h h), (e230 h x1)⟩) (op (d1 x2 x1) (d1 x2 x1)) x2 (e230 (d1 x2 x1) x1)
  have e236 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d1 x0 x1)) = x0 := fun x0 x1 => ((e235 x1 x0) : (op (d1 x0 x1) (d1 x0 x1)) = x0)
  have e237 : ∀ (x0 x1 : M), (op x0 x0) = (op (op x1 x1) x0) := fun x0 x1 => (((e12 x1 (op x0 x0)).symm : (op x0 x0) = (op (op x1 x1) (d1 (op x0 x0) x1))).trans ((congrArg (fun (h : M) => (op (op x1 x1) h)) (e230 x0 x1)) : (op (op x1 x1) (d1 (op x0 x0) x1)) = (op (op x1 x1) x0)))
  have e294 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => (((e237 x0 (d1 x1 x0)) : (op x0 x0) = (op (op (d1 x1 x0) (d1 x1 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e236 x1 x0)) : (op (op (d1 x1 x0) (d1 x1 x0)) x0) = (op x1 x0)))
  have e312 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 x1 x1) := fun x0 x1 => ((((e151 x0 x1).symm : (d2 x0 x1) = (op (d4 x0) (op x1 x1))).trans ((e294 (op x1 x1) (d4 x0)).symm : (op (d4 x0) (op x1 x1)) = (op (op x1 x1) (op x1 x1)))).trans ((e40 x1 x1) : (op (op x1 x1) (op x1 x1)) = (d3 x1 x1)))
  have e321 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => (((e312 (d3 x1 x0) x0).symm : (d3 x0 x0) = (d2 (d3 x1 x0) x0)).trans ((e41 x1 x0) : (d2 (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e321 ua ua).symm.trans (e321 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

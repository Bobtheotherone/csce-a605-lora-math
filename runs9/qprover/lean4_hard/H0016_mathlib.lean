import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x0 x2)) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x0 x2)) x1) (op x0 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 (op x1 x2)) x0) (op x1 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op (op x1 (op x1 x2)) x0) (op x1 x1)) x0))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op h x0) (op x2 x2)) x0)))) (s2_3 x2 x1 x0).symm) : (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = (op x0 (op x0 (op (op (op (op x2 (op x2 (op (op (op (op x1 (op x1 x0)) x2) (op x1 x1)) x2))) x0) (op x2 x2)) x0)))).trans ((s2_3 x0 x2 (op (op (op (op x1 (op x1 x0)) x2) (op x1 x1)) x2)) : (op x0 (op x0 (op (op (op (op x2 (op x2 (op (op (op (op x1 (op x1 x0)) x2) (op x1 x1)) x2))) x0) (op x2 x2)) x0))) = x2))
    have s2_10 : c900 = c901 := ((((s2_7 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op c900 c900) (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op c900 c900) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op c900 c900) (op c900 c900)) c900))) = (op c900 (op c900 (op (op (op c900 c900) (op c901 c901)) c900))))).trans ((s2_7 c900 c900 c901) : (op c900 (op c900 (op (op (op c900 c900) (op c901 c901)) c900))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 (op x1 x2)) x0) (op x1 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op (op x1 (op x1 x2)) x0) (op x1 x1)) x0))) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e15 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op (op x0 x3) (op (op x0 x3) x2)) x0) (op (op x0 x3) (op x0 x3))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op (op h (op h x2)) x0) (op h h)) x0)), (e6 x0 h x2)⟩) (op x0 (op (op (op (op (op x0 x3) (op (op x0 x3) x2)) x0) (op (op x0 x3) (op x0 x3))) x0)) x3 (e6 x0 (op x0 x3) x2)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op (op x1 (op x1 x1)) x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op x0 (op (op (op (op x1 (op x1 x1)) x0) (op x1 x1)) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0) (op (op x0 x1) (op x0 x1))) x0))).trans ((e15 x0 (op x0 x1) x1) : (op x0 (op (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e27 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op x0 (op x3 x0))) (op (op x0 (op x0 (op x3 x0))) x2)) x0) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op (op h (op h x2)) x0) (op h h)), (e6 x0 h x2)⟩) (op (op (op (op x0 (op x0 (op x3 x0))) (op (op x0 (op x0 (op x3 x0))) x2)) x0) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) x3 (e6 x0 (op x0 (op x0 (op x3 x0))) x2)
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x0 (op x0 x0)) x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) = (d3 x0 x1) := fun x0 x1 => ((e28 x0 x1).symm : (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) = (d3 x0 x1))
  have e30 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e28 x1 x0)) : (op x0 (op x0 (op (d3 x1 x0) x0))) = (op x0 (op x0 (op (op (op (op x1 (op x1 x1)) x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op x0 (op (op (op (op x1 (op x1 x1)) x0) (op x1 x1)) x0))) = x1))
  have e31 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0))) x0) = x1 := fun x0 x1 => (((e28 (op x0 (op x0 (op x1 x0))) x0) : (d3 (op x0 (op x0 (op x1 x0))) x0) = (op (op (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e27 x0 (op x0 (op x0 (op x1 x0))) x1) : (op (op (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op h x0) (op x2 x2)) x0)))) (e6 x2 x1 x0).symm) : (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = (op x0 (op x0 (op (op (op (op x2 (op x2 (op (op (op (op x1 (op x1 x0)) x2) (op x1 x1)) x2))) x0) (op x2 x2)) x0)))).trans ((e6 x0 x2 (op (op (op (op x1 (op x1 x0)) x2) (op x1 x1)) x2)) : (op x0 (op x0 (op (op (op (op x2 (op x2 (op (op (op (op x1 (op x1 x0)) x2) (op x1 x1)) x2))) x0) (op x2 x2)) x0))) = x2))
  have e59 : ∀ (x0 x2 : M), (op (d3 (op x0 (op x0 x2)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d3 h x0) x0), (e30 x0 h)⟩) (op (d3 (op x0 (op x0 x2)) x0) x0) x2 (e30 x0 (op x0 (op x0 x2)))
  have e60 : ∀ (x0 x1 : M), (op (d3 (op x0 (op x0 x1)) x0) x0) = x1 := fun x0 x1 => ((e59 x0 x1) : (op (d3 (op x0 (op x0 x1)) x0) x0) = x1)
  have e66 : ∀ (x0 x2 : M), (op x0 (op x0 (op (d3 x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op x0 (op x0 (op h x0))), (e31 x0 h)⟩) (op x0 (op x0 (op (d3 x2 x0) x0))) x2 (e31 x0 (d3 x2 x0))
  obtain ⟨d4, e67⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e68 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d4 x1 x0) := fun x0 x1 => ((e67 x1 x0).symm : (op x0 (op x0 (op x1 x0))) = (d4 x1 x0))
  have e70 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e67 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op x1 (op x1 (op (d3 x0 x1) x1)))).trans ((e66 x1 x0) : (op x1 (op x1 (op (d3 x0 x1) x1))) = x0))
  have e87 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e19 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op x0 (op x0 (op x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e68 x0 x1)) : (d1 (op x0 (op x0 (op x1 x0))) x0) = (d1 (d4 x1 x0) x0)))
  have e101 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 (op x1 x0)) x1))) (e60 x1 x0).symm) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1))).trans ((e19 (d3 (op x1 (op x1 x0)) x1) x1) : (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e107 : ∀ (x0 x1 : M), (op (op (op (i1 x0) x0) x1) x0) = (d3 (i1 x0) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op (i1 x0) x0) x1) h)) (e7 x0).symm) : (op (op (op (i1 x0) x0) x1) x0) = (op (op (op (i1 x0) x0) x1) (op (i1 x0) (i1 x0)))).trans ((congrArg (fun (h : M) => (op (op (op (i1 x0) h) x1) (op (i1 x0) (i1 x0)))) (e7 x0).symm) : (op (op (op (i1 x0) x0) x1) (op (i1 x0) (i1 x0))) = (op (op (op (i1 x0) (op (i1 x0) (i1 x0))) x1) (op (i1 x0) (i1 x0))))).trans ((e29 (i1 x0) x1) : (op (op (op (i1 x0) (op (i1 x0) (i1 x0))) x1) (op (i1 x0) (i1 x0))) = (d3 (i1 x0) x1)))
  have e138 : ∀ (x0 x2 : M), (d3 (op (d1 x0 x2) (op (d1 x0 x2) x0)) (d1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op h (op h x0)) h), (e101 x0 h)⟩) (d3 (op (d1 x0 x2) (op (d1 x0 x2) x0)) (d1 x0 x2)) x2 (e101 x0 (d1 x0 x2))
  obtain ⟨d5, e139⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (d3 (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e140 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = (d5 x0 x1) := fun x0 x1 => ((e139 x0 x1).symm : (d3 (op x0 (op x0 x1)) x0) = (d5 x0 x1))
  have e141 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e139 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x1 (op x1 x0)) x1))).trans ((e101 x0 x1) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e142 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e139 (d1 x0 x1) x0) : (d5 (d1 x0 x1) x0) = (d3 (op (d1 x0 x1) (op (d1 x0 x1) x0)) (d1 x0 x1))).trans ((e138 x0 x1) : (d3 (op (d1 x0 x1) (op (d1 x0 x1) x0)) (d1 x0 x1)) = x1))
  have e147 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e141 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e18 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  have e150 : ∀ (x0 x1 : M), (d5 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x1 x0))) (e19 x1 x0).symm) : (d5 x0 (op x1 x0)) = (d5 (d1 (op x1 x0) x1) (op x1 x0))).trans ((e142 (op x1 x0) x1) : (d5 (d1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e157 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d4 (d5 x0 x1) x0) := fun x0 x1 => (((e70 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d4 (d3 (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e140 x0 x1)) : (d4 (d3 (op x0 (op x0 x1)) x0) x0) = (d4 (d5 x0 x1) x0)))
  have e191 : ∀ (x0 : M), (d1 (d4 x0 x0) x0) = (d4 (d5 x0 x0) x0) := fun x0 => (((e87 x0 x0).symm : (d1 (d4 x0 x0) x0) = (op x0 (op x0 x0))).trans ((e157 x0 x0) : (op x0 (op x0 x0)) = (d4 (d5 x0 x0) x0)))
  have e246 : ∀ (x0 x1 : M), (d3 (i1 x0) (d1 x1 (op (i1 x0) x0))) = (op x1 x0) := fun x0 x1 => (((e107 x0 (d1 x1 (op (i1 x0) x0))).symm : (d3 (i1 x0) (d1 x1 (op (i1 x0) x0))) = (op (op (op (i1 x0) x0) (d1 x1 (op (i1 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e18 (op (i1 x0) x0) x1)) : (op (op (op (i1 x0) x0) (d1 x1 (op (i1 x0) x0))) x0) = (op x1 x0)))
  have e252 : ∀ (x0 x1 : M), (op (op (i1 x0) x0) x1) = (d5 x0 (d3 (i1 x0) x1)) := fun x0 x1 => (((e150 x0 (op (op (i1 x0) x0) x1)).symm : (op (op (i1 x0) x0) x1) = (d5 x0 (op (op (op (i1 x0) x0) x1) x0))).trans ((congrArg (fun (h : M) => (d5 x0 h)) (e107 x0 x1)) : (d5 x0 (op (op (op (i1 x0) x0) x1) x0)) = (d5 x0 (d3 (i1 x0) x1))))
  have e291 : ∀ (x0 x1 : M), (d1 (d5 x0 (d3 (i1 x0) x1)) (op (i1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (i1 x0) x0))) (e252 x0 x1).symm) : (d1 (d5 x0 (d3 (i1 x0) x1)) (op (i1 x0) x0)) = (d1 (op (op (i1 x0) x0) x1) (op (i1 x0) x0))).trans ((e19 (op (i1 x0) x0) x1) : (d1 (op (op (i1 x0) x0) x1) (op (i1 x0) x0)) = x1))
  have e320 : ∀ (x0 x2 : M), (d5 x0 (d3 (i1 x0) (d1 x2 (op (i1 x0) x0)))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 h (op (i1 x0) x0))) (fun (h : M) => ⟨(d5 x0 (d3 (i1 x0) h)), (e291 x0 h)⟩) (d5 x0 (d3 (i1 x0) (d1 x2 (op (i1 x0) x0)))) x2 (e291 x0 (d1 x2 (op (i1 x0) x0)))
  obtain ⟨d6, e321⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d5 x1 (d3 (i1 x1) x0)) := ⟨fun x0 x1 => (d5 x1 (d3 (i1 x1) x0)), fun x0 x1 => rfl⟩
  have e323 : ∀ (x0 x1 : M), (d1 (d6 x0 x1) (op (i1 x1) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (i1 x1) x1))) (e321 x0 x1)) : (d1 (d6 x0 x1) (op (i1 x1) x1)) = (d1 (d5 x1 (d3 (i1 x1) x0)) (op (i1 x1) x1))).trans ((e291 x1 x0) : (d1 (d5 x1 (d3 (i1 x1) x0)) (op (i1 x1) x1)) = x0))
  have e324 : ∀ (x0 x1 : M), (d6 (d1 x0 (op (i1 x1) x1)) x1) = x0 := fun x0 x1 => (((e321 (d1 x0 (op (i1 x1) x1)) x1) : (d6 (d1 x0 (op (i1 x1) x1)) x1) = (d5 x1 (d3 (i1 x1) (d1 x0 (op (i1 x1) x1))))).trans ((e320 x1 x0) : (d5 x1 (d3 (i1 x1) (d1 x0 (op (i1 x1) x1)))) = x0))
  have e339 : ∀ (x0 x1 : M), (op (d6 x0 x1) x1) = (d3 (i1 x1) x0) := fun x0 x1 => (((e246 x1 (d6 x0 x1)).symm : (op (d6 x0 x1) x1) = (d3 (i1 x1) (d1 (d6 x0 x1) (op (i1 x1) x1)))).trans ((congrArg (fun (h : M) => (d3 (i1 x1) h)) (e323 x0 x1)) : (d3 (i1 x1) (d1 (d6 x0 x1) (op (i1 x1) x1))) = (d3 (i1 x1) x0)))
  have e341 : ∀ (x1 x2 : M), (d1 (d6 x2 x1) (op (i1 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d6 h x1)) (fun (h : M) => ⟨(d1 h (op (i1 x1) x1)), (e324 h x1)⟩) (d1 (d6 x2 x1) (op (i1 x1) x1)) x2 (e324 (d6 x2 x1) x1)
  obtain ⟨d7, e342⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d1 x0 (op (i1 x1) x1)) := ⟨fun x0 x1 => (d1 x0 (op (i1 x1) x1)), fun x0 x1 => rfl⟩
  have e344 : ∀ (x0 x1 : M), (d6 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e342 x0 x1)) : (d6 (d7 x0 x1) x1) = (d6 (d1 x0 (op (i1 x1) x1)) x1)).trans ((e324 x0 x1) : (d6 (d1 x0 (op (i1 x1) x1)) x1) = x0))
  have e345 : ∀ (x0 x1 : M), (d7 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((e342 (d6 x0 x1) x1) : (d7 (d6 x0 x1) x1) = (d1 (d6 x0 x1) (op (i1 x1) x1))).trans ((e341 x1 x0) : (d1 (d6 x0 x1) (op (i1 x1) x1)) = x0))
  have e346 : ∀ (x0 x1 : M), (d6 (d1 x0 (d4 (d5 x1 x1) x1)) (op x1 x1)) = x0 := fun x0 x1 => (((((congrArg (fun (h : M) => (d6 (d1 x0 h) (op x1 x1))) (e191 x1).symm) : (d6 (d1 x0 (d4 (d5 x1 x1) x1)) (op x1 x1)) = (d6 (d1 x0 (d1 (d4 x1 x1) x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (d6 (d1 x0 h) (op x1 x1))) (e87 x1 x1).symm) : (d6 (d1 x0 (d1 (d4 x1 x1) x1)) (op x1 x1)) = (d6 (d1 x0 (op x1 (op x1 x1))) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d6 (d1 x0 (op h (op x1 x1))) (op x1 x1))) (e8 x1).symm) : (d6 (d1 x0 (op x1 (op x1 x1))) (op x1 x1)) = (d6 (d1 x0 (op (i1 (op x1 x1)) (op x1 x1))) (op x1 x1)))).trans ((e324 x0 (op x1 x1)) : (d6 (d1 x0 (op (i1 (op x1 x1)) (op x1 x1))) (op x1 x1)) = x0))
  have e393 : ∀ (x0 x1 : M), (d3 (i1 x0) (d7 x1 x0)) = (op x1 x0) := fun x0 x1 => (((e339 (d7 x1 x0) x0).symm : (d3 (i1 x0) (d7 x1 x0)) = (op (d6 (d7 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e344 x1 x0)) : (op (d6 (d7 x1 x0) x0) x0) = (op x1 x0)))
  have e421 : ∀ (x0 x1 : M), (d4 (op x0 x1) (d7 x0 x1)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d7 x0 x1))) (e393 x1 x0).symm) : (d4 (op x0 x1) (d7 x0 x1)) = (d4 (d3 (i1 x1) (d7 x0 x1)) (d7 x0 x1))).trans ((e70 (i1 x1) (d7 x0 x1)) : (d4 (d3 (i1 x1) (d7 x0 x1)) (d7 x0 x1)) = (i1 x1)))
  have e435 : ∀ (x0 x1 : M), (d4 x0 (d7 (d5 x1 x0) x1)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d7 (d5 x1 x0) x1))) (e147 x1 x0).symm) : (d4 x0 (d7 (d5 x1 x0) x1)) = (d4 (op (d5 x1 x0) x1) (d7 (d5 x1 x0) x1))).trans ((e421 (d5 x1 x0) x1) : (d4 (op (d5 x1 x0) x1) (d7 (d5 x1 x0) x1)) = (i1 x1)))
  obtain ⟨d8, e585⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d1 x0 (d4 (d5 x1 x1) x1)) := ⟨fun x0 x1 => (d1 x0 (d4 (d5 x1 x1) x1)), fun x0 x1 => rfl⟩
  have e587 : ∀ (x0 x1 : M), (d6 (d8 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (op x1 x1))) (e585 x0 x1)) : (d6 (d8 x0 x1) (op x1 x1)) = (d6 (d1 x0 (d4 (d5 x1 x1) x1)) (op x1 x1))).trans ((e346 x0 x1) : (d6 (d1 x0 (d4 (d5 x1 x1) x1)) (op x1 x1)) = x0))
  have e601 : ∀ (x0 x1 : M), (d7 x0 (op x1 x1)) = (d8 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d7 h (op x1 x1))) (e587 x0 x1).symm) : (d7 x0 (op x1 x1)) = (d7 (d6 (d8 x0 x1) (op x1 x1)) (op x1 x1))).trans ((e345 (d8 x0 x1) (op x1 x1)) : (d7 (d6 (d8 x0 x1) (op x1 x1)) (op x1 x1)) = (d8 x0 x1)))
  have e603 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x1 (d8 x0 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x1 x1))) (e587 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d6 (d8 x0 x1) (op x1 x1)) (op x1 x1))).trans ((e339 (d8 x0 x1) (op x1 x1)) : (op (d6 (d8 x0 x1) (op x1 x1)) (op x1 x1)) = (d3 (i1 (op x1 x1)) (d8 x0 x1)))).trans ((congrArg (fun (h : M) => (d3 h (d8 x0 x1))) (e8 x1)) : (d3 (i1 (op x1 x1)) (d8 x0 x1)) = (d3 x1 (d8 x0 x1))))
  have e648 : ∀ (x0 x1 : M), (d4 x0 (d8 (d5 (op x1 x1) x0) x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 x0 h)) (e601 (d5 (op x1 x1) x0) x1).symm) : (d4 x0 (d8 (d5 (op x1 x1) x0) x1)) = (d4 x0 (d7 (d5 (op x1 x1) x0) (op x1 x1)))).trans ((e435 x0 (op x1 x1)) : (d4 x0 (d7 (d5 (op x1 x1) x0) (op x1 x1))) = (i1 (op x1 x1)))).trans ((e8 x1) : (i1 (op x1 x1)) = x1))
  have e788 : ∀ (x0 x2 : M), (d8 (d5 (op (d4 x0 x2) (d4 x0 x2)) x0) (d4 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d8 (d5 (op h h) x0) h), (e648 x0 h)⟩) (d8 (d5 (op (d4 x0 x2) (d4 x0 x2)) x0) (d4 x0 x2)) x2 (e648 x0 (d4 x0 x2))
  obtain ⟨d10, e789⟩ : ∃ d10 : M → M → M, ∀ (x0 x1 : M), (d10 x0 x1) = (d8 (d5 (op x0 x0) x1) x0) := ⟨fun x0 x1 => (d8 (d5 (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e792 : ∀ (x0 x1 : M), (d10 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e789 (d4 x0 x1) x0) : (d10 (d4 x0 x1) x0) = (d8 (d5 (op (d4 x0 x1) (d4 x0 x1)) x0) (d4 x0 x1))).trans ((e788 x0 x1) : (d8 (d5 (op (d4 x0 x1) (d4 x0 x1)) x0) (d4 x0 x1)) = x1))
  have e813 : ∀ (x0 x1 : M), (d10 x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d10 h (d3 x0 x1))) (e70 x0 x1).symm) : (d10 x0 (d3 x0 x1)) = (d10 (d4 (d3 x0 x1) x1) (d3 x0 x1))).trans ((e792 (d3 x0 x1) x1) : (d10 (d4 (d3 x0 x1) x1) (d3 x0 x1)) = x1))
  have e4514 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 (d8 (op x1 x2) x0)) x2) = x0 := fun x0 x1 x2 => (((((e18 x2 (d4 (d3 x0 (d8 (op x1 x2) x0)) x2)).symm : (d4 (d3 x0 (d8 (op x1 x2) x0)) x2) = (op x2 (d1 (d4 (d3 x0 (d8 (op x1 x2) x0)) x2) x2))).trans ((congrArg (fun (h : M) => (op x2 h)) (e87 x2 (d3 x0 (d8 (op x1 x2) x0))).symm) : (op x2 (d1 (d4 (d3 x0 (d8 (op x1 x2) x0)) x2) x2)) = (op x2 (op x2 (op (d3 x0 (d8 (op x1 x2) x0)) x2))))).trans ((congrArg (fun (h : M) => (op x2 (op x2 (op h x2)))) (e603 (op x1 x2) x0).symm) : (op x2 (op x2 (op (d3 x0 (d8 (op x1 x2) x0)) x2))) = (op x2 (op x2 (op (op (op x1 x2) (op x0 x0)) x2))))).trans ((e38 x2 x1 x0) : (op x2 (op x2 (op (op (op x1 x2) (op x0 x0)) x2))) = x0))
  have e4533 : ∀ (x0 x1 x2 : M), (d8 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((((e813 x2 (d8 (op x0 x1) x2)).symm : (d8 (op x0 x1) x2) = (d10 x2 (d3 x2 (d8 (op x0 x1) x2)))).trans ((congrArg (fun (h : M) => (d10 h (d3 x2 (d8 (op x0 x1) x2)))) (e4514 x2 x0 x1).symm) : (d10 x2 (d3 x2 (d8 (op x0 x1) x2))) = (d10 (d4 (d3 x2 (d8 (op x0 x1) x2)) x1) (d3 x2 (d8 (op x0 x1) x2))))).trans ((e792 (d3 x2 (d8 (op x0 x1) x2)) x1) : (d10 (d4 (d3 x2 (d8 (op x0 x1) x2)) x1) (d3 x2 (d8 (op x0 x1) x2))) = x1))
  have e4558 : ∀ (x0 x1 x2 : M), (d8 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d8 h x1)) (e147 x2 x0).symm) : (d8 x0 x1) = (d8 (op (d5 x2 x0) x2) x1)).trans ((e4533 (d5 x2 x0) x2 x1) : (d8 (op (d5 x2 x0) x2) x1) = x2))
  intro ua ub
  exact (e4558 ua ua ua).symm.trans (e4558 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x0 x2)) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) x2) (op x2 (op (op x0 (op x3 x0)) (op x2 x2))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) x2) (op x2 (op (op x0 (op x3 x0)) (op x2 x2)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x1) (op x1 (op (op x2 (op x3 x2)) (op x1 x1)))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) x1) (op x1 (op (op x2 (op x3 x2)) (op x1 x1)))) = x2)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c910).symm : c900 = (op (op (op c900 c900) c900) (op c900 (op (op c900 (op c910 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) c900) (op c900 (op h (op c900 c900))))) s2_4) : (op (op (op c900 c900) c900) (op c900 (op (op c900 (op c910 c900)) (op c900 c900)))) = (op (op (op c900 c900) c900) (op c900 (op (op c901 (op c910 c901)) (op c900 c900)))))).trans ((s2_3 c900 c900 c901 c910) : (op (op (op c900 c900) c900) (op c900 (op (op c901 (op c910 c901)) (op c900 c900)))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x1) (op x1 (op (op x2 (op x3 x2)) (op x1 x1)))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) x1) (op x1 (op (op x2 (op x3 x2)) (op x1 x1)))) = x2)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x1 x3 x4 : M), (op x1 (op (op (op (op (op x0 x1) x1) x4) (op x3 (op (op (op x0 x1) x1) x4))) (op x1 x1))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 x1) x1) h)) (fun (h : M) => ⟨(op x1 (op (op h (op x3 h)) (op x1 x1))), (e4 x0 x1 h x3)⟩) (op x1 (op (op (op (op (op x0 x1) x1) x4) (op x3 (op (op (op x0 x1) x1) x4))) (op x1 x1))) x4 (e4 x0 x1 (op (op (op x0 x1) x1) x4) x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op x0 x0)) (op x1 x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 (op x0 x0)) (op x1 x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x1) h)) (e10 x2 x1)) : (op (op (op x0 x1) x1) (d1 x2 x1)) = (op (op (op x0 x1) x1) (op x1 (op (op x2 (op x2 x2)) (op x1 x1))))).trans ((e4 x0 x1 x2 x2) : (op (op (op x0 x1) x1) (op x1 (op (op x2 (op x2 x2)) (op x1 x1)))) = x2))
  have e13 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x1) x2) x1) = x2 := fun x0 x1 x2 => (((e10 (op (op (op x0 x1) x1) x2) x1) : (d1 (op (op (op x0 x1) x1) x2) x1) = (op x1 (op (op (op (op (op x0 x1) x1) x2) (op (op (op (op x0 x1) x1) x2) (op (op (op x0 x1) x1) x2))) (op x1 x1)))).trans ((e9 x0 x1 (op (op (op x0 x1) x1) x2) x2) : (op x1 (op (op (op (op (op x0 x1) x1) x2) (op (op (op (op x0 x1) x1) x2) (op (op (op x0 x1) x1) x2))) (op x1 x1))) = x2))
  have e31 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x1) (d1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (op (op x0 x1) x1) h), (e13 x0 x1 h)⟩) (op (op (op x0 x1) x1) (d1 x3 x1)) x3 (e13 x0 x1 (d1 x3 x1))
  obtain ⟨d2, e32⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x1) x0) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x0), fun x0 x1 => rfl⟩
  have e33 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x0) = (d2 x0 x1) := fun x0 x1 => ((e32 x0 x1).symm : (op (op (op x0 x1) x1) x0) = (d2 x0 x1))
  have e34 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e32 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op (op x0 x1) x1) x0) x1)).trans ((e13 x0 x1 x0) : (d1 (op (op (op x0 x1) x1) x0) x1) = x0))
  have e35 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e32 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (op (op (d1 x0 x1) x1) x1) (d1 x0 x1))).trans ((e31 (d1 x0 x1) x1 x0) : (op (op (op (d1 x0 x1) x1) x1) (d1 x0 x1)) = x0))
  have e37 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = (d1 x1 x0) := fun x0 x1 x2 => (((e13 x0 x0 (op x0 (op (op x1 (op x2 x1)) (op x0 x0)))).symm : (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = (d1 (op (op (op x0 x0) x0) (op x0 (op (op x1 (op x2 x1)) (op x0 x0)))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e4 x0 x0 x1 x2)) : (d1 (op (op (op x0 x0) x0) (op x0 (op (op x1 (op x2 x1)) (op x0 x0)))) x0) = (d1 x1 x0)))
  have e39 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 (d1 x0 x1)) x2) (d1 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op (op h (d1 x0 x1)) x2) (d1 x0 x1))) (e12 x0 x1 x0).symm) : (d1 (op (op x0 (d1 x0 x1)) x2) (d1 x0 x1)) = (d1 (op (op (op (op (op x0 x1) x1) (d1 x0 x1)) (d1 x0 x1)) x2) (d1 x0 x1))).trans ((e13 (op (op x0 x1) x1) (d1 x0 x1) x2) : (d1 (op (op (op (op (op x0 x1) x1) (d1 x0 x1)) (d1 x0 x1)) x2) (d1 x0 x1)) = x2))
  have e52 : ∀ (x0 x1 : M), (op (d2 x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1 x0))) (e33 x0 x0).symm) : (op (d2 x0 x0) (d1 x1 x0)) = (op (op (op (op x0 x0) x0) x0) (d1 x1 x0))).trans ((e12 (op x0 x0) x0 x1) : (op (op (op (op x0 x0) x0) x0) (d1 x1 x0)) = x1))
  have e65 : ∀ (x0 x1 : M), (i1 (op (d1 x0 x1) x0) (d2 x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op (d1 x0 x1) h) (d2 x1 x1))) (e52 x1 x0).symm) : (i1 (op (d1 x0 x1) x0) (d2 x1 x1)) = (i1 (op (d1 x0 x1) (op (d2 x1 x1) (d1 x0 x1))) (d2 x1 x1))).trans ((e6 (d1 x0 x1) (d2 x1 x1)) : (i1 (op (d1 x0 x1) (op (d2 x1 x1) (d1 x0 x1))) (d2 x1 x1)) = (d1 x0 x1)))
  have e67 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x0) h)) (e34 x1 x0).symm) : (op (d2 x0 x0) x1) = (op (d2 x0 x0) (d1 (d2 x1 x0) x0))).trans ((e52 x0 (d2 x1 x0)) : (op (d2 x0 x0) (d1 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e71 : ∀ (x0 x1 : M), (i1 (d2 (op x0 (d2 x1 x1)) x1) x0) = (d2 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e67 x1 (op x0 (d2 x1 x1))).symm) : (i1 (d2 (op x0 (d2 x1 x1)) x1) x0) = (i1 (op (d2 x1 x1) (op x0 (d2 x1 x1))) x0)).trans ((e6 (d2 x1 x1) x0) : (i1 (op (d2 x1 x1) (op x0 (d2 x1 x1))) x0) = (d2 x1 x1)))
  have e72 : ∀ (x0 x1 : M), (i1 (op x0 (d2 x0 x1)) (d2 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (d2 x1 x1))) (e67 x1 x0).symm) : (i1 (op x0 (d2 x0 x1)) (d2 x1 x1)) = (i1 (op x0 (op (d2 x1 x1) x0)) (d2 x1 x1))).trans ((e6 x0 (d2 x1 x1)) : (i1 (op x0 (op (d2 x1 x1) x0)) (d2 x1 x1)) = x0))
  have e112 : ∀ (x0 x1 x3 : M), (op (op x0 (d1 x0 x1)) (d1 x3 (d1 x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h (d1 x0 x1))) (fun (h : M) => ⟨(op (op x0 (d1 x0 x1)) h), (e39 x0 x1 h)⟩) (op (op x0 (d1 x0 x1)) (d1 x3 (d1 x0 x1))) x3 (e39 x0 x1 (d1 x3 (d1 x0 x1)))
  obtain ⟨d3, e113⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x1 (d1 x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (d1 x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e115 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1 x2) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x2))) (e113 x0 x1 x2)) : (d1 (d3 x0 x1 x2) (d1 x1 x2)) = (d1 (op (op x1 (d1 x1 x2)) x0) (d1 x1 x2))).trans ((e39 x1 x2 x0) : (d1 (op (op x1 (d1 x1 x2)) x0) (d1 x1 x2)) = x0))
  have e116 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 (d1 x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => (((e113 (d1 x0 (d1 x1 x2)) x1 x2) : (d3 (d1 x0 (d1 x1 x2)) x1 x2) = (op (op x1 (d1 x1 x2)) (d1 x0 (d1 x1 x2)))).trans ((e112 x1 x2 x0) : (op (op x1 (d1 x1 x2)) (d1 x0 (d1 x1 x2))) = x0))
  have e124 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x1 x2))) (e115 x0 x1 x2).symm) : (d2 x0 (d1 x1 x2)) = (d2 (d1 (d3 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2))).trans ((e35 (d3 x0 x1 x2) (d1 x1 x2)) : (d2 (d1 (d3 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2)) = (d3 x0 x1 x2)))
  have e251 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x2) = (op x2 (op x0 (op x2 x2))) := fun x0 x1 x2 => (((e37 x2 (i1 x0 x1) x1).symm : (d1 (i1 x0 x1) x2) = (op x2 (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op x2 x2)))).trans ((congrArg (fun (h : M) => (op x2 (op h (op x2 x2)))) (e5 x0 x1)) : (op x2 (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op x2 x2))) = (op x2 (op x0 (op x2 x2)))))
  have e272 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (d2 (op x2 (op x0 (op x2 x2))) x2) := fun x0 x1 x2 => (((e35 (i1 x0 x1) x2).symm : (i1 x0 x1) = (d2 (d1 (i1 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e251 x0 x1 x2)) : (d2 (d1 (i1 x0 x1) x2) x2) = (d2 (op x2 (op x0 (op x2 x2))) x2)))
  have e329 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => ((((e272 (op x0 (op x1 x0)) x2 x0) : (i1 (op x0 (op x1 x0)) x2) = (d2 (op x0 (op (op x0 (op x1 x0)) (op x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e37 x0 x0 x1)) : (d2 (op x0 (op (op x0 (op x1 x0)) (op x0 x0))) x0) = (d2 (d1 x0 x0) x0))).trans ((e35 x0 x0) : (d2 (d1 x0 x0) x0) = x0))
  have e342 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2) (op x1 (i1 x3 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op h (op x1 h)), (e329 h x1 x2)⟩) (op (i1 x3 x2) (op x1 (i1 x3 x2))) x3 (e329 (i1 x3 x2) x1 x2)
  obtain ⟨d4, e343⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e344 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d4 x0) := fun x0 => ((e343 x0).symm : (op x0 (op x0 x0)) = (d4 x0))
  have e345 : ∀ (x0 x1 : M), (i1 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e343 x0)) : (i1 (d4 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e329 x0 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e346 : ∀ (x0 x1 : M), (d4 (i1 x0 x1)) = x0 := fun x0 x1 => (((e343 (i1 x0 x1)) : (d4 (i1 x0 x1)) = (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e342 (i1 x0 x1) x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1))) = x0))
  have e360 : ∀ (x0 x1 : M), (op x0 (op (d4 x1) (op x0 x0))) = (d1 x1 x0) := fun x0 x1 => (((e251 (d4 x1) x0 x0).symm : (op x0 (op (d4 x1) (op x0 x0))) = (d1 (i1 (d4 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e345 x1 x0)) : (d1 (i1 (d4 x1) x0) x0) = (d1 x1 x0)))
  have e364 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d4 x0) := fun x0 x1 => (((e346 (op x0 (d2 x0 x1)) (d2 x1 x1)).symm : (op x0 (d2 x0 x1)) = (d4 (i1 (op x0 (d2 x0 x1)) (d2 x1 x1)))).trans ((congrArg (fun (h : M) => (d4 h)) (e72 x0 x1)) : (d4 (i1 (op x0 (d2 x0 x1)) (d2 x1 x1))) = (d4 x0)))
  have e365 : ∀ (x0 x1 : M), (op (d1 x0 x1) x0) = (d4 (d1 x0 x1)) := fun x0 x1 => (((e346 (op (d1 x0 x1) x0) (d2 x1 x1)).symm : (op (d1 x0 x1) x0) = (d4 (i1 (op (d1 x0 x1) x0) (d2 x1 x1)))).trans ((congrArg (fun (h : M) => (d4 h)) (e65 x0 x1)) : (d4 (i1 (op (d1 x0 x1) x0) (d2 x1 x1))) = (d4 (d1 x0 x1))))
  have e366 : ∀ (x0 x1 : M), (d2 (op x0 (d2 x1 x1)) x1) = (d4 (d2 x1 x1)) := fun x0 x1 => (((e346 (d2 (op x0 (d2 x1 x1)) x1) x0).symm : (d2 (op x0 (d2 x1 x1)) x1) = (d4 (i1 (d2 (op x0 (d2 x1 x1)) x1) x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e71 x0 x1)) : (d4 (i1 (d2 (op x0 (d2 x1 x1)) x1) x0)) = (d4 (d2 x1 x1))))
  have e381 : ∀ (x0 x1 : M), (i1 x0 x1) = (d2 (op x0 (d4 x0)) x0) := fun x0 x1 => (((e272 x0 x1 x0) : (i1 x0 x1) = (d2 (op x0 (op x0 (op x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e344 x0)) : (d2 (op x0 (op x0 (op x0 x0))) x0) = (d2 (op x0 (d4 x0)) x0)))
  have e416 : ∀ (x0 : M), (i1 (d2 (d4 x0) x0) x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 (d2 h x0) x0)) (e364 x0 x0).symm) : (i1 (d2 (d4 x0) x0) x0) = (i1 (d2 (op x0 (d2 x0 x0)) x0) x0)).trans ((e71 x0 x0) : (i1 (d2 (op x0 (d2 x0 x0)) x0) x0) = (d2 x0 x0)))
  have e471 : ∀ (x0 : M), (d4 (d2 (op x0 (d4 x0)) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e381 x0 x0).symm) : (d4 (d2 (op x0 (d4 x0)) x0)) = (d4 (i1 x0 x0))).trans ((e346 x0 x0) : (d4 (i1 x0 x0)) = x0))
  have e472 : ∀ (x1 : M), (d2 (op (d4 x1) (d4 (d4 x1))) (d4 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d4 h)) (fun (h : M) => ⟨(d2 (op h (d4 h)) h), (e471 h)⟩) (d2 (op (d4 x1) (d4 (d4 x1))) (d4 x1)) x1 (e471 (d4 x1))
  obtain ⟨d5, e473⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (d2 (op x0 (d4 x0)) x0) := ⟨fun x0 => (d2 (op x0 (d4 x0)) x0), fun x0 => rfl⟩
  have e474 : ∀ (x0 : M), (d2 (op x0 (d4 x0)) x0) = (d5 x0) := fun x0 => ((e473 x0).symm : (d2 (op x0 (d4 x0)) x0) = (d5 x0))
  have e475 : ∀ (x0 : M), (d4 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e473 x0)) : (d4 (d5 x0)) = (d4 (d2 (op x0 (d4 x0)) x0))).trans ((e471 x0) : (d4 (d2 (op x0 (d4 x0)) x0)) = x0))
  have e476 : ∀ (x0 : M), (d5 (d4 x0)) = x0 := fun x0 => (((e473 (d4 x0)) : (d5 (d4 x0)) = (d2 (op (d4 x0) (d4 (d4 x0))) (d4 x0))).trans ((e472 x0) : (d2 (op (d4 x0) (d4 (d4 x0))) (d4 x0)) = x0))
  have e488 : ∀ (x0 x1 : M), (i1 x0 x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e475 x0).symm) : (i1 x0 x1) = (i1 (d4 (d5 x0)) x1)).trans ((e345 (d5 x0) x1) : (i1 (d4 (d5 x0)) x1) = (d5 x0)))
  have e492 : ∀ (x0 : M), (op x0 (d4 x0)) = (d1 (d5 x0) x0) := fun x0 => (((e34 (op x0 (d4 x0)) x0).symm : (op x0 (d4 x0)) = (d1 (d2 (op x0 (d4 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e474 x0)) : (d1 (d2 (op x0 (d4 x0)) x0) x0) = (d1 (d5 x0) x0)))
  have e514 : ∀ (x0 : M), (d5 (d2 (d4 x0) x0)) = (d2 x0 x0) := fun x0 => (((e488 (d2 (d4 x0) x0) x0).symm : (d5 (d2 (d4 x0) x0)) = (i1 (d2 (d4 x0) x0) x0)).trans ((e416 x0) : (i1 (d2 (d4 x0) x0) x0) = (d2 x0 x0)))
  have e516 : ∀ (x0 : M), (d2 (d5 x0) (d5 x0)) = (d5 (d2 x0 (d5 x0))) := fun x0 => (((e514 (d5 x0)).symm : (d2 (d5 x0) (d5 x0)) = (d5 (d2 (d4 (d5 x0)) (d5 x0)))).trans ((congrArg (fun (h : M) => (d5 (d2 h (d5 x0)))) (e475 x0)) : (d5 (d2 (d4 (d5 x0)) (d5 x0))) = (d5 (d2 x0 (d5 x0)))))
  have e517 : ∀ (x0 : M), (d2 (d4 x0) x0) = (d4 (d2 x0 x0)) := fun x0 => (((e475 (d2 (d4 x0) x0)).symm : (d2 (d4 x0) x0) = (d4 (d5 (d2 (d4 x0) x0)))).trans ((congrArg (fun (h : M) => (d4 h)) (e514 x0)) : (d4 (d5 (d2 (d4 x0) x0))) = (d4 (d2 x0 x0))))
  have e518 : ∀ (x0 : M), (d1 (d4 (d2 x0 x0)) x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e517 x0).symm) : (d1 (d4 (d2 x0 x0)) x0) = (d1 (d2 (d4 x0) x0) x0)).trans ((e34 (d4 x0) x0) : (d1 (d2 (d4 x0) x0) x0) = (d4 x0)))
  have e672 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = (d4 x1) := fun x0 x1 => ((((e34 (op x0 (d2 x1 x1)) x1).symm : (op x0 (d2 x1 x1)) = (d1 (d2 (op x0 (d2 x1 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e366 x0 x1)) : (d1 (d2 (op x0 (d2 x1 x1)) x1) x1) = (d1 (d4 (d2 x1 x1)) x1))).trans ((e518 x1) : (d1 (d4 (d2 x1 x1)) x1) = (d4 x1)))
  have e681 : ∀ (x0 x1 : M), (d4 (d1 (d2 x0 x0) x1)) = (d4 x0) := fun x0 x1 => (((e365 (d2 x0 x0) x1).symm : (d4 (d1 (d2 x0 x0) x1)) = (op (d1 (d2 x0 x0) x1) (d2 x0 x0))).trans ((e672 (d1 (d2 x0 x0) x1) x0) : (op (d1 (d2 x0 x0) x1) (d2 x0 x0)) = (d4 x0)))
  have e728 : ∀ (x0 x1 : M), (d1 (d2 x0 x0) x1) = x0 := fun x0 x1 => ((((e476 (d1 (d2 x0 x0) x1)).symm : (d1 (d2 x0 x0) x1) = (d5 (d4 (d1 (d2 x0 x0) x1)))).trans ((congrArg (fun (h : M) => (d5 h)) (e681 x0 x1)) : (d5 (d4 (d1 (d2 x0 x0) x1))) = (d5 (d4 x0)))).trans ((e476 x0) : (d5 (d4 x0)) = x0))
  have e741 : ∀ (x1 x2 : M), (d2 (d1 x2 x1) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(d2 h h), (e728 h x1)⟩) (d2 (d1 x2 x1) (d1 x2 x1)) x2 (e728 (d1 x2 x1) x1)
  have e742 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x0 x1) = x0 := fun x0 x1 => (((e124 (d1 x0 x1) x0 x1).symm : (d3 (d1 x0 x1) x0 x1) = (d2 (d1 x0 x1) (d1 x0 x1))).trans ((e741 x1 x0) : (d2 (d1 x0 x1) (d1 x0 x1)) = x0))
  have e743 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => (((e35 (d2 x0 x0) x1).symm : (d2 x0 x0) = (d2 (d1 (d2 x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e728 x0 x1)) : (d2 (d1 (d2 x0 x0) x1) x1) = (d2 x0 x1)))
  have e745 : ∀ (x0 x1 x2 : M), (d2 x0 x0) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((e116 (d2 x0 x0) x1 x2).symm : (d2 x0 x0) = (d3 (d1 (d2 x0 x0) (d1 x1 x2)) x1 x2)).trans ((congrArg (fun (h : M) => (d3 h x1 x2)) (e728 x0 (d1 x1 x2))) : (d3 (d1 (d2 x0 x0) (d1 x1 x2)) x1 x2) = (d3 x0 x1 x2)))
  have e763 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e743 (d1 x0 x1) x2).symm : (d2 (d1 x0 x1) x2) = (d2 (d1 x0 x1) (d1 x0 x1))).trans ((e124 (d1 x0 x1) x0 x1) : (d2 (d1 x0 x1) (d1 x0 x1)) = (d3 (d1 x0 x1) x0 x1))).trans ((e742 x0 x1) : (d3 (d1 x0 x1) x0 x1) = x0))
  have e770 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = (d4 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e743 x1 x2).symm) : (op x0 (d2 x1 x2)) = (op x0 (d2 x1 x1))).trans ((e672 x0 x1) : (op x0 (d2 x1 x1)) = (d4 x1)))
  have e789 : ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op x1 x0) := fun x0 x1 x2 => ((((e124 x0 x1 x2).symm : (d3 x0 x1 x2) = (d2 x0 (d1 x1 x2))).trans ((e67 (d1 x1 x2) x0).symm : (d2 x0 (d1 x1 x2)) = (op (d2 (d1 x1 x2) (d1 x1 x2)) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e763 x1 x2 (d1 x1 x2))) : (op (d2 (d1 x1 x2) (d1 x1 x2)) x0) = (op x1 x0)))
  have e850 : ∀ (x0 x1 : M), (op x0 (d5 (d2 x1 x1))) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (op x0 (d5 h))) (e743 x1 (d5 x1))) : (op x0 (d5 (d2 x1 x1))) = (op x0 (d5 (d2 x1 (d5 x1))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e516 x1).symm) : (op x0 (d5 (d2 x1 (d5 x1)))) = (op x0 (d2 (d5 x1) (d5 x1))))).trans ((e770 x0 (d5 x1) (d5 x1)) : (op x0 (d2 (d5 x1) (d5 x1))) = (d4 (d5 x1)))).trans ((e475 x1) : (d4 (d5 x1)) = x1))
  have e882 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1 x1) := fun x0 x1 => (((e789 x1 x0 x0).symm : (op x0 x1) = (d3 x1 x0 x0)).trans ((e745 x1 x0 x0).symm : (d3 x1 x0 x0) = (d2 x1 x1)))
  have e975 : ∀ (x0 x2 : M), (d5 (d2 (op x0 x2) (op x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d5 (d2 h h)), (e850 x0 h)⟩) (d5 (d2 (op x0 x2) (op x0 x2))) x2 (e850 x0 (op x0 x2))
  have e976 : ∀ (x0 x1 : M), (d5 (d2 (op x0 x1) (op x0 x1))) = x1 := fun x0 x1 => ((e975 x0 x1) : (d5 (d2 (op x0 x1) (op x0 x1))) = x1)
  have e994 : ∀ (x0 x1 : M), (d4 x0) = (d5 x1) := fun x0 x1 => (((((((((e770 (d4 x1) x0 x0).symm : (d4 x0) = (op (d4 x1) (d2 x0 x0))).trans ((congrArg (fun (h : M) => (op (d4 x1) h)) (e882 x0 x0).symm) : (op (d4 x1) (d2 x0 x0)) = (op (d4 x1) (op x0 x0)))).trans ((e976 x0 (op (d4 x1) (op x0 x0))).symm : (op (d4 x1) (op x0 x0)) = (d5 (d2 (op x0 (op (d4 x1) (op x0 x0))) (op x0 (op (d4 x1) (op x0 x0))))))).trans ((congrArg (fun (h : M) => (d5 (d2 h (op x0 (op (d4 x1) (op x0 x0)))))) (e360 x0 x1)) : (d5 (d2 (op x0 (op (d4 x1) (op x0 x0))) (op x0 (op (d4 x1) (op x0 x0))))) = (d5 (d2 (d1 x1 x0) (op x0 (op (d4 x1) (op x0 x0))))))).trans ((congrArg (fun (h : M) => (d5 (d2 (d1 x1 x0) (op x0 (op (d4 x1) h))))) (e882 x0 x0)) : (d5 (d2 (d1 x1 x0) (op x0 (op (d4 x1) (op x0 x0))))) = (d5 (d2 (d1 x1 x0) (op x0 (op (d4 x1) (d2 x0 x0))))))).trans ((congrArg (fun (h : M) => (d5 (d2 (d1 x1 x0) (op x0 h)))) (e770 (d4 x1) x0 x0)) : (d5 (d2 (d1 x1 x0) (op x0 (op (d4 x1) (d2 x0 x0))))) = (d5 (d2 (d1 x1 x0) (op x0 (d4 x0)))))).trans ((congrArg (fun (h : M) => (d5 (d2 (d1 x1 x0) h))) (e492 x0)) : (d5 (d2 (d1 x1 x0) (op x0 (d4 x0)))) = (d5 (d2 (d1 x1 x0) (d1 (d5 x0) x0))))).trans ((congrArg (fun (h : M) => (d5 h)) (e763 x1 x0 (d1 (d5 x0) x0))) : (d5 (d2 (d1 x1 x0) (d1 (d5 x0) x0))) = (d5 x1)))
  have e1006 : ∀ (x0 x1 : M), (d5 x0) = x1 := fun x0 x1 => (((e994 (d5 x1) x0).symm : (d5 x0) = (d4 (d5 x1))).trans ((e475 x1) : (d4 (d5 x1)) = x1))
  intro ua ub
  exact (e1006 ua ua).symm.trans (e1006 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) x2) (op x2 (op (op x0 (op x3 x0)) (op x2 x2))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

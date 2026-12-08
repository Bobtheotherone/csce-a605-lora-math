import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op (op x0 x3) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op (op x0 x3) x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x1)) x0) (op (op x2 x3) x2)) (op x0 x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x0 x1)) x0) (op (op x2 x3) x2)) (op x0 x0)) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c910).symm : c900 = (op (op (op (op c900 (op c900 c900)) c900) (op (op c900 c910) c900)) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op (op c900 (op c900 c900)) c900) h) (op c900 c900))) s2_4) : (op (op (op (op c900 (op c900 c900)) c900) (op (op c900 c910) c900)) (op c900 c900)) = (op (op (op (op c900 (op c900 c900)) c900) (op (op c901 c910) c901)) (op c900 c900)))).trans ((s2_3 c900 c900 c901 c910) : (op (op (op (op c900 (op c900 c900)) c900) (op (op c901 c910) c901)) (op c900 c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x1)) x0) (op (op x2 x3) x2)) (op x0 x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x0 x1)) x0) (op (op x2 x3) x2)) (op x0 x0)) = x2)
  have e5 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e9 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 (op x0 x1)) x0) (op (op (op x4 (op x0 x0)) x3) (op x4 (op x0 x0)))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) x0) (op (op h x3) h)), (e4 x0 x1 h x3)⟩) (op (op (op x0 (op x0 x1)) x0) (op (op (op x4 (op x0 x0)) x3) (op x4 (op x0 x0)))) x4 (e4 x0 x1 (op x4 (op x0 x0)) x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) x1) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) x1) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x1 x0)) x1) (op (op x0 x0) x0)) (op x1 x1))).trans ((e4 x1 x0 x0 x0) : (op (op (op (op x1 (op x1 x0)) x1) (op (op x0 x0) x0)) (op x1 x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e10 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x1 (op x0 (op x1 x1)))) x1) (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op x0 (op x1 x1))))).trans ((e9 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x1 (op x0 (op x1 x1)))) x1) (op (op (op x0 (op x1 x1)) (op x0 (op x1 x1))) (op x0 (op x1 x1)))) = x0))
  have e19 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1) = (op (op (op (op x2 (op x2 x3)) x2) x0) (op x2 x2)) := fun x0 x1 x2 x3 => (((e4 x2 x3 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (op (op (op x2 (op x2 x3)) x2) (op (op (i1 x0 x1) x1) (i1 x0 x1))) (op x2 x2))).trans ((congrArg (fun (h : M) => (op (op (op (op x2 (op x2 x3)) x2) h) (op x2 x2))) (e5 x0 x1)) : (op (op (op (op x2 (op x2 x3)) x2) (op (op (i1 x0 x1) x1) (i1 x0 x1))) (op x2 x2)) = (op (op (op (op x2 (op x2 x3)) x2) x0) (op x2 x2))))
  have e23 : ∀ (x0 x1 : M), (i1 (op x0 (d1 x0 x1)) (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op h (d1 x0 x1)) (op x1 x1))) (e12 x0 x1).symm) : (i1 (op x0 (d1 x0 x1)) (op x1 x1)) = (i1 (op (op (d1 x0 x1) (op x1 x1)) (d1 x0 x1)) (op x1 x1))).trans ((e6 (d1 x0 x1) (op x1 x1)) : (i1 (op (op (d1 x0 x1) (op x1 x1)) (d1 x0 x1)) (op x1 x1)) = (d1 x0 x1)))
  have e39 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x0) x2) = x0 := fun x0 x1 x2 => (((e19 (op (op x0 x1) x0) x2 x0 x0) : (i1 (op (op x0 x1) x0) x2) = (op (op (op (op x0 (op x0 x0)) x0) (op (op x0 x1) x0)) (op x0 x0))).trans ((e4 x0 x0 x0 x1) : (op (op (op (op x0 (op x0 x0)) x0) (op (op x0 x1) x0)) (op x0 x0)) = x0))
  have e42 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1) x2) = (op (op (op x2 (op x2 x3)) x2) x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x2)) (e19 x0 x1 x2 x3)) : (d1 (i1 x0 x1) x2) = (d1 (op (op (op (op x2 (op x2 x3)) x2) x0) (op x2 x2)) x2)).trans ((e13 (op (op (op x2 (op x2 x3)) x2) x0) x2) : (d1 (op (op (op (op x2 (op x2 x3)) x2) x0) (op x2 x2)) x2) = (op (op (op x2 (op x2 x3)) x2) x0)))
  have e45 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x2) x1) (i1 x3 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op (op h x1) h), (e39 h x1 x2)⟩) (op (op (i1 x3 x2) x1) (i1 x3 x2)) x3 (e39 (i1 x3 x2) x1 x2)
  obtain ⟨d2, e46⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (i1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e46 x0)) : (i1 (d2 x0) x1) = (i1 (op (op x0 x0) x0) x1)).trans ((e39 x0 x0 x1) : (i1 (op (op x0 x0) x0) x1) = x0))
  have e49 : ∀ (x0 x1 : M), (d2 (i1 x0 x1)) = x0 := fun x0 x1 => (((e46 (i1 x0 x1)) : (d2 (i1 x0 x1)) = (op (op (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e45 (i1 x0 x1) x1 x0) : (op (op (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x0))
  have e50 : ∀ (x0 x1 x2 : M), (op (op (i1 x0 x1) x2) (i1 x0 x1)) = x0 := fun x0 x1 x2 => ((e45 x2 x1 x0) : (op (op (i1 x0 x1) x2) (i1 x0 x1)) = x0)
  have e51 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1)) (e5 x0 x2).symm) : (i1 x0 x1) = (i1 (op (op (i1 x0 x2) x2) (i1 x0 x2)) x1)).trans ((e39 (i1 x0 x2) x2 x1) : (i1 (op (op (i1 x0 x2) x2) (i1 x0 x2)) x1) = (i1 x0 x2)))
  have e60 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e48 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (i1 (d2 x0) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (i1 (d2 x0) x1))) (e48 x0 x1).symm) : (op (op x0 x1) (i1 (d2 x0) x1)) = (op (op (i1 (d2 x0) x1) x1) (i1 (d2 x0) x1)))).trans ((e5 (d2 x0) x1) : (op (op (i1 (d2 x0) x1) x1) (i1 (d2 x0) x1)) = (d2 x0)))
  have e65 : ∀ (x0 x1 : M), (op x0 (d1 x0 x1)) = (d2 (d1 x0 x1)) := fun x0 x1 => (((e49 (op x0 (d1 x0 x1)) (op x1 x1)).symm : (op x0 (d1 x0 x1)) = (d2 (i1 (op x0 (d1 x0 x1)) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d2 h)) (e23 x0 x1)) : (d2 (i1 (op x0 (d1 x0 x1)) (op x1 x1))) = (d2 (d1 x0 x1))))
  have e84 : ∀ (x0 x1 x2 x3 : M), (op (op (i1 x0 x1) x2) (i1 x0 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h x2) (i1 x0 x3))) (e51 x0 x3 x1).symm) : (op (op (i1 x0 x1) x2) (i1 x0 x3)) = (op (op (i1 x0 x3) x2) (i1 x0 x3))).trans ((e50 x0 x3 x2) : (op (op (i1 x0 x3) x2) (i1 x0 x3)) = x0))
  have e86 : ∀ (x0 x1 : M), (op (d2 x0) (op x0 x1)) = (d2 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 x1))) (e60 x0 x1).symm) : (op (d2 x0) (op x0 x1)) = (op (op (op x0 x1) x0) (op x0 x1))).trans ((e60 (op x0 x1) x0) : (op (op (op x0 x1) x0) (op x0 x1)) = (d2 (op x0 x1))))
  have e95 : ∀ (x0 : M), (d1 (d2 (op x0 x0)) x0) = (d2 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e86 x0 x0).symm) : (d1 (d2 (op x0 x0)) x0) = (d1 (op (d2 x0) (op x0 x0)) x0)).trans ((e13 (d2 x0) x0) : (d1 (op (d2 x0) (op x0 x0)) x0) = (d2 x0)))
  have e98 : ∀ (x0 x1 x2 : M), (op (d2 (op (i1 x0 x1) x2)) x0) = (d2 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (d2 (op (i1 x0 x1) x2)) h)) (e84 x0 x1 x2 x0).symm) : (op (d2 (op (i1 x0 x1) x2)) x0) = (op (d2 (op (i1 x0 x1) x2)) (op (op (i1 x0 x1) x2) (i1 x0 x0)))).trans ((e86 (op (i1 x0 x1) x2) (i1 x0 x0)) : (op (d2 (op (i1 x0 x1) x2)) (op (op (i1 x0 x1) x2) (i1 x0 x0))) = (d2 (op (op (i1 x0 x1) x2) (i1 x0 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e84 x0 x1 x2 x0)) : (d2 (op (op (i1 x0 x1) x2) (i1 x0 x0))) = (d2 x0)))
  have e107 : ∀ (x0 x1 x2 : M), (d2 (op (i1 (op x0 x0) x1) x2)) = (d2 x0) := fun x0 x1 x2 => ((((e13 (d2 (op (i1 (op x0 x0) x1) x2)) x0).symm : (d2 (op (i1 (op x0 x0) x1) x2)) = (d1 (op (d2 (op (i1 (op x0 x0) x1) x2)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e98 (op x0 x0) x1 x2)) : (d1 (op (d2 (op (i1 (op x0 x0) x1) x2)) (op x0 x0)) x0) = (d1 (d2 (op x0 x0)) x0))).trans ((e95 x0) : (d1 (d2 (op x0 x0)) x0) = (d2 x0)))
  have e111 : ∀ (x0 x1 x2 : M), (op (i1 (op x0 x0) x1) x2) = x0 := fun x0 x1 x2 => ((((e48 (op (i1 (op x0 x0) x1) x2) x0).symm : (op (i1 (op x0 x0) x1) x2) = (i1 (d2 (op (i1 (op x0 x0) x1) x2)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e107 x0 x1 x2)) : (i1 (d2 (op (i1 (op x0 x0) x1) x2)) x0) = (i1 (d2 x0) x0))).trans ((e48 x0 x0) : (i1 (d2 x0) x0) = x0))
  have e116 : ∀ (x1 x2 x3 : M), (i1 (op (op x3 x2) (op x3 x2)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(i1 (op h h) x1), (e111 h x1 x2)⟩) (i1 (op (op x3 x2) (op x3 x2)) x1) x3 (e111 (op x3 x2) x1 x2)
  obtain ⟨d3, e117⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i1 (op x0 x0) x0) := ⟨fun x0 => (i1 (op x0 x0) x0), fun x0 => rfl⟩
  have e119 : ∀ (x0 x1 : M), (op (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e117 x0)) : (op (d3 x0) x1) = (op (i1 (op x0 x0) x0) x1)).trans ((e111 x0 x0 x1) : (op (i1 (op x0 x0) x0) x1) = x0))
  have e120 : ∀ (x0 x1 : M), (d3 (op x0 x1)) = x0 := fun x0 x1 => (((e117 (op x0 x1)) : (d3 (op x0 x1)) = (i1 (op (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((e116 (op x0 x1) x1 x0) : (i1 (op (op x0 x1) (op x0 x1)) (op x0 x1)) = x0))
  have e134 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e119 x0 (op x1 x1)).symm) : (d1 x0 x1) = (d1 (op (d3 x0) (op x1 x1)) x1)).trans ((e13 (d3 x0) x1) : (d1 (op (d3 x0) (op x1 x1)) x1) = (d3 x0)))
  have e137 : ∀ (x0 x1 : M), (d2 (d1 (d3 x0) x1)) = x0 := fun x0 x1 => (((e65 (d3 x0) x1).symm : (d2 (d1 (d3 x0) x1)) = (op (d3 x0) (d1 (d3 x0) x1))).trans ((e119 x0 (d1 (d3 x0) x1)) : (op (d3 x0) (d1 (d3 x0) x1)) = x0))
  have e143 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d2 x0)) := fun x0 x1 => (((e120 (op x0 x1) x0).symm : (op x0 x1) = (d3 (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e60 x0 x1)) : (d3 (op (op x0 x1) x0)) = (d3 (d2 x0))))
  have e163 : ∀ (x0 : M), (d2 (d3 (d3 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e134 (d3 x0) x0).symm) : (d2 (d3 (d3 x0))) = (d2 (d1 (d3 x0) x0))).trans ((e137 x0 x0) : (d2 (d1 (d3 x0) x0)) = x0))
  have e164 : ∀ (x1 : M), (d3 (d3 (d2 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(d3 (d3 h)), (e163 h)⟩) (d3 (d3 (d2 x1))) x1 (e163 (d2 x1))
  have e165 : ∀ (x0 : M), (d3 (d3 (d2 x0))) = x0 := fun x0 => ((e164 x0) : (d3 (d3 (d2 x0))) = x0)
  have e168 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e163 x0).symm) : (i1 x0 x1) = (i1 (d2 (d3 (d3 x0))) x1)).trans ((e48 (d3 (d3 x0)) x1) : (i1 (d2 (d3 (d3 x0))) x1) = (d3 (d3 x0))))
  have e171 : ∀ (x0 : M), (d2 (d3 x0)) = (d3 (d2 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 (d3 h))) (e165 x0).symm) : (d2 (d3 x0)) = (d2 (d3 (d3 (d3 (d2 x0)))))).trans ((e163 (d3 (d2 x0))) : (d2 (d3 (d3 (d3 (d2 x0))))) = (d3 (d2 x0))))
  have e172 : ∀ (x0 x1 : M), (d3 (d2 (d2 x0))) = (d3 (d3 (d3 x1))) := fun x0 x1 => ((((((((((e143 (d2 x0) x1).symm : (d3 (d2 (d2 x0))) = (op (d2 x0) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e165 (d2 x0)).symm) : (op (d2 x0) x1) = (op (d3 (d3 (d2 (d2 x0)))) x1))).trans ((congrArg (fun (h : M) => (op (d3 h) x1)) (e171 (d2 x0)).symm) : (op (d3 (d3 (d2 (d2 x0)))) x1) = (op (d3 (d2 (d3 (d2 x0)))) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e143 (d3 (d2 x0)) x0).symm) : (op (d3 (d2 (d3 (d2 x0)))) x1) = (op (op (d3 (d2 x0)) x0) x1))).trans ((congrArg (fun (h : M) => (op (op h x0) x1)) (e143 x0 (d3 (d2 x0))).symm) : (op (op (d3 (d2 x0)) x0) x1) = (op (op (op x0 (d3 (d2 x0))) x0) x1))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x1)) (e143 x0 x0).symm) : (op (op (op x0 (d3 (d2 x0))) x0) x1) = (op (op (op x0 (op x0 x0)) x0) x1))).trans ((e42 x1 x0 x0 x0).symm : (op (op (op x0 (op x0 x0)) x0) x1) = (d1 (i1 x1 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e168 x1 x0)) : (d1 (i1 x1 x0) x0) = (d1 (d3 (d3 x1)) x0))).trans ((e134 (d3 (d3 x1)) x0) : (d1 (d3 (d3 x1)) x0) = (d3 (d3 (d3 x1)))))
  have e173 : ∀ (x0 x1 : M), (d3 x0) = (d3 (d2 (d2 x1))) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h)) (e165 x0).symm) : (d3 x0) = (d3 (d3 (d3 (d2 x0))))).trans ((e172 x1 (d2 x0)).symm : (d3 (d3 (d3 (d2 x0)))) = (d3 (d2 (d2 x1)))))
  have e181 : ∀ (x0 x1 : M), (d3 (d2 (d2 x0))) = x1 := fun x0 x1 => (((e173 (d3 (d2 x1)) x0).symm : (d3 (d2 (d2 x0))) = (d3 (d3 (d2 x1)))).trans ((e165 x1) : (d3 (d3 (d2 x1))) = x1))
  intro ua ub
  exact (e181 ua ua).symm.trans (e181 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op (op x0 x3) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x0)) x2)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x0)) x2)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c910 (op c910 c900)) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 h) c900)) c900)) s2_4) : (op (op c910 (op (op c910 (op c910 c900)) c900)) c900) = (op (op c910 (op (op c910 (op c910 c901)) c900)) c900))).trans ((s2_3 c910 c901 c900) : (op (op c910 (op (op c910 (op c910 c901)) c900)) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x1 (op x0 (op x0 x2)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (i1 x1 (op x0 (op x0 x2))))) (s4_6 (op x0 (op x0 x2)) x1).symm) : (op (op x0 x1) (i1 x1 (op x0 (op x0 x2)))) = (op (op x0 (op (op x0 (op x0 x2)) (i1 x1 (op x0 (op x0 x2))))) (i1 x1 (op x0 (op x0 x2))))).trans ((s4_5 x0 x2 (i1 x1 (op x0 (op x0 x2)))) : (op (op x0 (op (op x0 (op x0 x2)) (i1 x1 (op x0 (op x0 x2))))) (i1 x1 (op x0 (op x0 x2)))) = x2))
    have s4_16 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((s4_6 (op x0 (op x0 x1)) (op x0 x1)).symm : (op x0 x1) = (op (op x0 (op x0 x1)) (i1 (op x0 x1) (op x0 (op x0 x1))))).trans ((s4_10 x0 (op x0 x1) x1) : (op (op x0 (op x0 x1)) (i1 (op x0 x1) (op x0 (op x0 x1)))) = x1))
    have s4_30 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((s4_16 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (s4_16 x0 x0).symm) : (op x0 x0) = (op (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (s4_16 x1 x0).symm) : (op (op x0 x0) x0) = (op (op x0 (op x1 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op h x0)) x0)) (s4_16 x0 x1).symm) : (op (op x0 (op x1 x0)) x0) = (op (op x0 (op (op x0 x1) x0)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x0)) x0)) (s4_16 x0 x1).symm) : (op (op x0 (op (op x0 x1) x0)) x0) = (op (op x0 (op (op x0 (op x0 x1)) x0)) x0))).trans ((s4_5 x0 x1 x0) : (op (op x0 (op (op x0 (op x0 x1)) x0)) x0) = x1))
    exact (((s4_30 c900 c900).symm : c900 = c900).trans ((s4_30 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op (i2 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x0 x1)) x1) x0 (e4 x1 (op x0 (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x0 x1)) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) (i1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) (i1 x1 x0))) (e7 x0 x1).symm) : (i2 (op x0 x1) (i1 x1 x0)) = (i2 (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0))).trans ((e10 x0 (i1 x1 x0)) : (i2 (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0)) = x0))
  have e15 : ∀ (x0 x1 : M), (i2 x0 (i1 (i1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 (i1 x0 x1) x1))) (e7 x1 x0).symm) : (i2 x0 (i1 (i1 x0 x1) x1)) = (i2 (op x1 (i1 x0 x1)) (i1 (i1 x0 x1) x1))).trans ((e14 x1 (i1 x0 x1)) : (i2 (op x1 (i1 x0 x1)) (i1 (i1 x0 x1) x1)) = x1))
  have e16 : ∀ (x0 x2 : M), (i1 (i1 x0 (i2 x0 x2)) (i2 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(i1 (i1 x0 h) h), (e15 x0 h)⟩) (i1 (i1 x0 (i2 x0 x2)) (i2 x0 x2)) x2 (e15 x0 (i2 x0 x2))
  have e17 : ∀ (x0 x1 : M), (i1 (i1 x0 (i2 x0 x1)) (i2 x0 x1)) = x1 := fun x0 x1 => ((e16 x0 x1) : (i1 (i1 x0 (i2 x0 x1)) (i2 x0 x1)) = x1)
  have e18 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = (i1 x0 (i2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i2 x0 x1) h)) (e17 x0 x1).symm) : (op (i2 x0 x1) x1) = (op (i2 x0 x1) (i1 (i1 x0 (i2 x0 x1)) (i2 x0 x1)))).trans ((e7 (i2 x0 x1) (i1 x0 (i2 x0 x1))) : (op (i2 x0 x1) (i1 (i1 x0 (i2 x0 x1)) (i2 x0 x1))) = (i1 x0 (i2 x0 x1))))
  have e21 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 (op x0 (op x3 x2))) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (op (op x0 (op x0 h)) x2)), (e6 x0 h x2)⟩) (op x0 (op (op x0 (op x0 (op x3 x2))) x2)) x3 (e6 x0 (op x3 x2) x2)
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x0 (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op x0 (op (op x0 (op x0 x0)) x1)) = (d1 x0 x1) := fun x0 x1 => ((e22 x0 x1).symm : (op x0 (op (op x0 (op x0 x0)) x1)) = (d1 x0 x1))
  have e25 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e22 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x0 x1) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x1))).trans ((e21 (op x0 x1) x1 x0) : (op (op x0 x1) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x1)) = x0))
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 (op x1 x0)) x2) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 x0)) x2), fun x0 x1 x2 => rfl⟩
  have e29 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d2 x1 x0 x2) := fun x0 x1 x2 => ((e28 x1 x0 x2).symm : (op (op x0 (op x0 x1)) x2) = (d2 x1 x0 x2))
  have e30 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e28 x1 x0 x2)) : (op (op x0 (d2 x1 x0 x2)) x2) = (op (op x0 (op (op x0 (op x0 x1)) x2)) x2)).trans ((e6 x0 x1 x2) : (op (op x0 (op (op x0 (op x0 x1)) x2)) x2) = x1))
  have e33 : ∀ (x0 x2 x3 : M), (op x0 (op x0 (op (op x0 (op x3 x2)) x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op h x2)) x2)) (fun (h : M) => ⟨(op x0 (op x0 h)), (e6 x0 h x2)⟩) (op x0 (op x0 (op (op x0 (op x3 x2)) x2))) x3 (e6 x0 (op (op x0 (op x3 x2)) x2) x2)
  have e34 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x0 (op x1 x2)) x2))) = x1 := fun x0 x1 x2 => ((e33 x0 x2 x1) : (op x0 (op x0 (op (op x0 (op x1 x2)) x2))) = x1)
  have e51 : ∀ (x0 x1 : M), (d1 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e7 x1 x0).symm) : (d1 x0 (i1 x0 x1)) = (d1 (op x1 (i1 x0 x1)) (i1 x0 x1))).trans ((e25 x1 (i1 x0 x1)) : (d1 (op x1 (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e58 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 (d2 x0 x1 x2))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 (d2 x0 x1 x2)))) (e30 x1 x0 x2).symm) : (i1 x0 (op x1 (d2 x0 x1 x2))) = (i1 (op (op x1 (d2 x0 x1 x2)) x2) (op x1 (d2 x0 x1 x2)))).trans ((e8 (op x1 (d2 x0 x1 x2)) x2) : (i1 (op (op x1 (d2 x0 x1 x2)) x2) (op x1 (d2 x0 x1 x2))) = x2))
  have e98 : ∀ (x0 x1 : M), (op x0 (d2 x0 x0 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e29 x0 x0 x1).symm) : (op x0 (d2 x0 x0 x1)) = (op x0 (op (op x0 (op x0 x0)) x1))).trans ((e23 x0 x1) : (op x0 (op (op x0 (op x0 x0)) x1)) = (d1 x0 x1)))
  have e99 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x0) = (d2 x0 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e98 x0 x1).symm) : (i1 (d1 x0 x1) x0) = (i1 (op x0 (d2 x0 x0 x1)) x0)).trans ((e8 x0 (d2 x0 x0 x1)) : (i1 (op x0 (d2 x0 x0 x1)) x0) = (d2 x0 x0 x1)))
  have e110 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x0 (op x0 x3)) x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op x0 (op h x2)) x2), (e34 x0 h x2)⟩) (op (op x0 (op (op x0 (op x0 x3)) x2)) x2) x3 (e34 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d3, e111⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e112 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x1) = (d3 x1 x0) := fun x0 x1 => ((e111 x1 x0).symm : (op (op x0 (op x1 x1)) x1) = (d3 x1 x0))
  have e113 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e111 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (op x0 (op x1 x1)) x1)))).trans ((e34 x0 x1 x1) : (op x0 (op x0 (op (op x0 (op x1 x1)) x1))) = x1))
  have e114 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e111 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (op x0 (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op x0 (op x0 x1)))).trans ((e110 x0 (op x0 (op x0 x1)) x1) : (op (op x0 (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op x0 (op x0 x1))) = x1))
  have e131 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e29 x0 x1 x1).symm) : (op x0 (op x0 (d2 x1 x0 x1))) = (op x0 (op x0 (op (op x0 (op x0 x1)) x1)))).trans ((e34 x0 x0 x1) : (op x0 (op x0 (op (op x0 (op x0 x1)) x1))) = x0))
  have e143 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (i1 x1 x0) := fun x0 x1 => (((e8 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (i1 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e113 x0 x1)) : (i1 (op x0 (op x0 (d3 x1 x0))) x0) = (i1 x1 x0)))
  have e157 : ∀ (x0 x1 : M), (d3 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (i2 x0 x1))) (e9 x0 x1).symm) : (d3 x0 (i2 x0 x1)) = (d3 (op (i2 x0 x1) (op (i2 x0 x1) x1)) (i2 x0 x1))).trans ((e114 (i2 x0 x1) x1) : (d3 (op (i2 x0 x1) (op (i2 x0 x1) x1)) (i2 x0 x1)) = x1))
  have e176 : ∀ (x0 : M), (d2 x0 x0 x0) = (d3 x0 x0) := fun x0 => (((e29 x0 x0 x0).symm : (d2 x0 x0 x0) = (op (op x0 (op x0 x0)) x0)).trans ((e112 x0 x0) : (op (op x0 (op x0 x0)) x0) = (d3 x0 x0)))
  have e203 : ∀ (x0 : M), (op (op x0 (d3 x0 x0)) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e176 x0).symm) : (op (op x0 (d3 x0 x0)) x0) = (op (op x0 (d2 x0 x0 x0)) x0)).trans ((e30 x0 x0 x0) : (op (op x0 (d2 x0 x0 x0)) x0) = x0))
  have e253 : ∀ (x0 : M), (op (i1 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e143 x0 x0).symm) : (op (i1 x0 x0) x0) = (op (op x0 (d3 x0 x0)) x0)).trans ((e203 x0) : (op (op x0 (d3 x0 x0)) x0) = x0))
  have e255 : ∀ (x0 : M), (i1 x0 x0) = (i2 x0 x0) := fun x0 => ((((e10 (i1 x0 x0) x0).symm : (i1 x0 x0) = (i2 (op (i1 x0 x0) (op (i1 x0 x0) x0)) x0)).trans ((congrArg (fun (h : M) => (i2 (op (i1 x0 x0) h) x0)) (e253 x0)) : (i2 (op (i1 x0 x0) (op (i1 x0 x0) x0)) x0) = (i2 (op (i1 x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (i2 h x0)) (e253 x0)) : (i2 (op (i1 x0 x0) x0) x0) = (i2 x0 x0)))
  have e271 : ∀ (x0 : M), (i1 x0 (i2 x0 x0)) = x0 := fun x0 => ((((e18 x0 x0).symm : (i1 x0 (i2 x0 x0)) = (op (i2 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e255 x0).symm) : (op (i2 x0 x0) x0) = (op (i1 x0 x0) x0))).trans ((e253 x0) : (op (i1 x0 x0) x0) = x0))
  have e272 : ∀ (x0 : M), (i2 x0 x0) = (d1 x0 x0) := fun x0 => (((e51 x0 (i2 x0 x0)).symm : (i2 x0 x0) = (d1 x0 (i1 x0 (i2 x0 x0)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e271 x0)) : (d1 x0 (i1 x0 (i2 x0 x0))) = (d1 x0 x0)))
  obtain ⟨d4, e303⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x0 (d2 x1 x0 x0)) := ⟨fun x0 x1 => (op x0 (d2 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e305 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e303 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (op x1 (d2 x0 x1 x1)))).trans ((e58 x0 x1 x1) : (i1 x0 (op x1 (d2 x0 x1 x1))) = x1))
  have e313 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e305 x0 x1).symm) : (d1 x0 x1) = (d1 x0 (i1 x0 (d4 x1 x0)))).trans ((e51 x0 (d4 x1 x0)) : (d1 x0 (i1 x0 (d4 x1 x0))) = (d4 x1 x0)))
  have e421 : ∀ (x0 x1 : M), (i1 (d4 x0 x1) x1) = (d2 x1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e313 x1 x0).symm) : (i1 (d4 x0 x1) x1) = (i1 (d1 x1 x0) x1)).trans ((e99 x1 x0) : (i1 (d1 x1 x0) x1) = (d2 x1 x1 x0)))
  have e431 : ∀ (x0 x1 : M), (i2 x0 (d2 x1 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d2 x1 x0 x1))) (e131 x0 x1).symm) : (i2 x0 (d2 x1 x0 x1)) = (i2 (op x0 (op x0 (d2 x1 x0 x1))) (d2 x1 x0 x1))).trans ((e10 x0 (d2 x1 x0 x1)) : (i2 (op x0 (op x0 (d2 x1 x0 x1))) (d2 x1 x0 x1)) = x0))
  have e436 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e131 x0 x0).symm) : (op x0 x0) = (op x0 (op x0 (op x0 (d2 x0 x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op h (d2 x0 x0 x0))))) (e131 x0 x0).symm) : (op x0 (op x0 (op x0 (d2 x0 x0 x0)))) = (op x0 (op x0 (op (op x0 (op x0 (d2 x0 x0 x0))) (d2 x0 x0 x0)))))).trans ((e34 x0 x0 (d2 x0 x0 x0)) : (op x0 (op x0 (op (op x0 (op x0 (d2 x0 x0 x0))) (d2 x0 x0 x0)))) = x0))
  have e444 : ∀ (x0 : M), (d4 x0 x0) = x0 := fun x0 => ((((((e313 x0 x0).symm : (d4 x0 x0) = (d1 x0 x0)).trans ((e272 x0).symm : (d1 x0 x0) = (i2 x0 x0))).trans ((e255 x0).symm : (i2 x0 x0) = (i1 x0 x0))).trans ((congrArg (fun (h : M) => (i1 h x0)) (e436 x0).symm) : (i1 x0 x0) = (i1 (op x0 x0) x0))).trans ((e8 x0 x0) : (i1 (op x0 x0) x0) = x0))
  have e455 : ∀ (x0 : M), (d3 x0 x0) = x0 := fun x0 => ((((((((e176 x0).symm : (d3 x0 x0) = (d2 x0 x0 x0)).trans ((e421 x0 x0).symm : (d2 x0 x0 x0) = (i1 (d4 x0 x0) x0))).trans ((congrArg (fun (h : M) => (i1 h x0)) (e444 x0)) : (i1 (d4 x0 x0) x0) = (i1 x0 x0))).trans ((e255 x0) : (i1 x0 x0) = (i2 x0 x0))).trans ((e272 x0) : (i2 x0 x0) = (d1 x0 x0))).trans ((e313 x0 x0) : (d1 x0 x0) = (d4 x0 x0))).trans ((e444 x0) : (d4 x0 x0) = x0))
  have e456 : ∀ (x0 x1 : M), (d2 x0 x1 x0) = x1 := fun x0 x1 => ((((e157 x1 (d2 x0 x1 x0)).symm : (d2 x0 x1 x0) = (d3 x1 (i2 x1 (d2 x0 x1 x0)))).trans ((congrArg (fun (h : M) => (d3 x1 h)) (e431 x1 x0)) : (d3 x1 (i2 x1 (d2 x0 x1 x0))) = (d3 x1 x1))).trans ((e455 x1) : (d3 x1 x1) = x1))
  have e459 : ∀ (x0 x1 : M), (i1 x0 x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 x0 h)) (e436 x1).symm) : (i1 x0 x1) = (i1 x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (i1 x0 (op x1 h))) (e456 x0 x1).symm) : (i1 x0 (op x1 x1)) = (i1 x0 (op x1 (d2 x0 x1 x0))))).trans ((e58 x0 x1 x0) : (i1 x0 (op x1 (d2 x0 x1 x0))) = x0))
  have e461 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e459 x0 (d4 x1 x0)).symm : x0 = (i1 x0 (d4 x1 x0))).trans ((e305 x0 x1) : (i1 x0 (d4 x1 x0)) = x1))
  intro ua ub
  exact (e461 ua ua).symm.trans (e461 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x0)) x2)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

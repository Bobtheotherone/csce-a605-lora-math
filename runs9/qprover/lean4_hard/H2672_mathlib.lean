import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x2 x3))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x2 x3))) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x1 x2))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x1 x2))) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 (op c900 c900))) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 (op c900 c900))) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c900 (op c900 c900))) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 (op c900 (op c900 c900))) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op c910 (op c900 (op c900 c900))) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x1 x2))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x1 x2))) (op x0 x3)) x0) (op x0 x0)) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x1 h)) (op x0 x3)) x0) (op x0 x0))) (s4_6 x1 x2).symm) : (op (op (op (op x0 (op x1 x2)) (op x0 x3)) x0) (op x0 x0)) = (op (op (op (op x0 (op x1 (op x1 (i1 x2 x1)))) (op x0 x3)) x0) (op x0 x0))).trans ((s4_5 x0 x1 (i1 x2 x1) x3) : (op (op (op (op x0 (op x1 (op x1 (i1 x2 x1)))) (op x0 x3)) x0) (op x0 x0)) = x3))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 x2)) x0) (op x0 x0))) (s4_6 x0 x1).symm) : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x0 x2)) x0) (op x0 x0))).trans ((s4_10 x0 x0 (i1 x1 x0) x2) : (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x0 x2)) x0) (op x0 x0)) = x2))
    have s4_21 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s4_16 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_29 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_21 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_21 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_37 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_29 (op x0 (op x0 x1)) x0).symm : x0 = (op (op (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((s4_21 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_37 c900 c900).symm : c900 = c900).trans ((s4_37 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op (i2 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x1 x2))) (op x0 x3)) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 (op x1 x2))) (op x0 x3)) x0) (op x0 x0)) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0)
  have e21 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 (op x1 x2))) (op x0 (op x4 (op x0 x0)))) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x1 (op x1 x2))) (op x0 h)) x0), (e6 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 (op x1 x2))) (op x0 (op x4 (op x0 x0)))) x0) x4 (e6 x0 x1 x2 (op x4 (op x0 x0)))
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e22 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e25 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e22 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e21 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e26 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x1 x2))) (op x0 (op x3 (op x0 x0)))) x0) = x3 := fun x0 x1 x2 x3 => ((e21 x0 x1 x2 x3) : (op (op (op x0 (op x1 (op x1 x2))) (op x0 (op x3 (op x0 x0)))) x0) = x3)
  obtain ⟨d2, e28⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x0 x0))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e28 x0 x1)) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 x0))) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e46 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e24 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e54 : ∀ (x1 x2 : M), (op (d2 (op x2 (op x1 x1)) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d2 h x1) x1), (e30 h x1)⟩) (op (d2 (op x2 (op x1 x1)) x1) x1) x2 (e30 (op x2 (op x1 x1)) x1)
  have e55 : ∀ (x0 x1 : M), (op (d2 (op x0 (op x1 x1)) x1) x1) = x0 := fun x0 x1 => ((e54 x1 x0) : (op (d2 (op x0 (op x1 x1)) x1) x1) = x0)
  obtain ⟨d3, e64⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e65 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e64 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e85 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e65 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e25 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e89 : ∀ (x0 x1 : M), (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (op x0 (op x1 x1)) x1))) (e55 x0 x1).symm) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1))).trans ((e8 (d2 (op x0 (op x1 x1)) x1) x1) : (i1 (op (d2 (op x0 (op x1 x1)) x1) x1) (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e117 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e46 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e25 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  obtain ⟨d4, e156⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (d2 (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e158 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e156 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d2 (op x0 (op x1 x1)) x1))).trans ((e89 x0 x1) : (i1 x0 (d2 (op x0 (op x1 x1)) x1)) = x1))
  have e166 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e158 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i1 x1 (d4 x0 x1)))).trans ((e7 (d4 x0 x1) x1) : (op (d4 x0 x1) (i1 x1 (d4 x0 x1))) = x1))
  have e206 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d1 x1 x2))), (e117 h x1 x2)⟩) (op (d1 x3 x2) (i1 x1 (d1 x1 x2))) x3 (e117 (d1 x3 x2) x1 x2)
  obtain ⟨d5, e207⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e209 : ∀ (x0 x1 : M), (d1 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e207 x0 x1)) : (d1 (d5 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e117 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e210 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e207 (d1 x0 x1) x1) : (d5 (d1 x0 x1) x1) = (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)))).trans ((e206 (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1))) = x0))
  have e216 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e209 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d5 x0 x1) x1) (op x1 x1))).trans ((e24 (d5 x0 x1) x1) : (op (d1 (d5 x0 x1) x1) (op x1 x1)) = (d5 x0 x1)))
  have e229 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e85 x0 x1).symm) : (d5 (op x0 x1) x1) = (d5 (d1 (d3 x0 x1) x1) x1)).trans ((e210 (d3 x0 x1) x1) : (d5 (d1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e4569 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x1 x2))) (op x0 (d5 x3 x0))) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op x1 x2))) (op x0 h)) x0)) (e216 x3 x0).symm) : (op (op (op x0 (op x1 (op x1 x2))) (op x0 (d5 x3 x0))) x0) = (op (op (op x0 (op x1 (op x1 x2))) (op x0 (op x3 (op x0 x0)))) x0)).trans ((e26 x0 x1 x2 x3) : (op (op (op x0 (op x1 (op x1 x2))) (op x0 (op x3 (op x0 x0)))) x0) = x3))
  have e4570 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x1 (op x1 x2))) (op x0 (d5 (op x4 x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 (op x1 x2))) (op x0 (d5 h x0))), (e4569 x0 x1 x2 h)⟩) (op (op x0 (op x1 (op x1 x2))) (op x0 (d5 (op x4 x0) x0))) x4 (e4569 x0 x1 x2 (op x4 x0))
  have e4571 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op x1 x2))) (op x0 (d3 x3 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 (op x1 x2))) (op x0 h))) (e229 x3 x0).symm) : (op (op x0 (op x1 (op x1 x2))) (op x0 (d3 x3 x0))) = (op (op x0 (op x1 (op x1 x2))) (op x0 (d5 (op x3 x0) x0)))).trans ((e4570 x0 x1 x2 x3) : (op (op x0 (op x1 (op x1 x2))) (op x0 (d5 (op x3 x0) x0))) = x3))
  have e4620 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (d3 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d3 x2 x0)))) (e9 x1 x0).symm) : (op (op x0 x1) (op x0 (d3 x2 x0))) = (op (op x0 (op (i2 x1 x0) (op (i2 x1 x0) x0))) (op x0 (d3 x2 x0)))).trans ((e4571 x0 (i2 x1 x0) x0 x2) : (op (op x0 (op (i2 x1 x0) (op (i2 x1 x0) x0))) (op x0 (d3 x2 x0))) = x2))
  have e4734 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d3 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (d3 x2 x1)))) (e7 x1 x0).symm) : (op x0 (op x1 (d3 x2 x1))) = (op (op x1 (i1 x0 x1)) (op x1 (d3 x2 x1)))).trans ((e4620 x1 (i1 x0 x1) x2) : (op (op x1 (i1 x0 x1)) (op x1 (d3 x2 x1))) = x2))
  have e4848 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e166 (op x0 (d3 x1 x0)) x0).symm : x0 = (op (d4 (op x0 (d3 x1 x0)) x0) (op x0 (d3 x1 x0)))).trans ((e4734 (d4 (op x0 (d3 x1 x0)) x0) x0 x1) : (op (d4 (op x0 (d3 x1 x0)) x0) (op x0 (d3 x1 x0))) = x1))
  intro ua ub
  exact (e4848 ua ua).symm.trans (e4848 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x2 x3))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

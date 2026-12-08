import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 x0))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 x0))) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : ∀ (x0 : M), (op (op (op (op x0 (op x0 (op c910 c901))) (op x0 c900)) x0) (op x0 x0)) = c900 := fun x0 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 h)) (op x0 c900)) x0) (op x0 x0))) s2_4.symm) : (op (op (op (op x0 (op x0 (op c910 c901))) (op x0 c900)) x0) (op x0 x0)) = (op (op (op (op x0 (op x0 (op c910 c900))) (op x0 c900)) x0) (op x0 x0))).trans ((s2_3 x0 c910 c900) : (op (op (op (op x0 (op x0 (op c910 c900))) (op x0 c900)) x0) (op x0 x0)) = c900))
    have s2_8 : c900 = c901 := ((((s2_5 c910).symm : c900 = (op (op (op (op c910 (op c910 (op c910 c901))) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c910 (op c910 c901))) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 (op c910 (op c910 c901))) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 (op c910 (op c910 c901))) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c910 c901) : (op (op (op (op c910 (op c910 (op c910 c901))) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 c910)) = (op c901 (op c911 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) (op x0 (op x2 x2))) x0) (op x0 x0)) = (op x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 h)) (op x0 (op x2 x2))) x0) (op x0 x0))) (s4_5 x2 x0 x1).symm) : (op (op (op (op x0 (op x0 x1)) (op x0 (op x2 x2))) x0) (op x0 x0)) = (op (op (op (op x0 (op x0 (op (op (op (op x2 (op x2 (op x0 x1))) (op x2 x1)) x2) (op x2 x2)))) (op x0 (op x2 x2))) x0) (op x0 x0))).trans ((s4_5 x0 (op (op (op x2 (op x2 (op x0 x1))) (op x2 x1)) x2) (op x2 x2)) : (op (op (op (op x0 (op x0 (op (op (op (op x2 (op x2 (op x0 x1))) (op x2 x1)) x2) (op x2 x2)))) (op x0 (op x2 x2))) x0) (op x0 x0)) = (op x2 x2)))
    have s4_42 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 (op x2 x2))) x0) (op x0 x0)) = (op x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x0 (op x2 x2))) x0) (op x0 x0))) (s4_6 x0 x1).symm) : (op (op (op (op x0 x1) (op x0 (op x2 x2))) x0) (op x0 x0)) = (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x0 (op x2 x2))) x0) (op x0 x0))).trans ((s4_15 x0 (i1 x1 x0) x2) : (op (op (op (op x0 (op x0 (i1 x1 x0))) (op x0 (op x2 x2))) x0) (op x0 x0)) = (op x2 x2)))
    have s4_45 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x2 x2))) x1) (op x1 x1)) = (op x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 (op x2 x2))) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 (op x2 x2))) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x2 x2))) x1) (op x1 x1))).trans ((s4_42 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x2 x2))) x1) (op x1 x1)) = (op x2 x2)))
    have s4_49 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op (op x1 x1) (op x1 x1))) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) (op (op x1 x1) (op x1 x1)))) (s4_5 (op x1 x1) x0 x0).symm) : (op (op x0 (op x1 x1)) (op (op x1 x1) (op x1 x1))) = (op (op (op (op (op (op (op x1 x1) (op (op x1 x1) (op x0 x0))) (op (op x1 x1) x0)) (op x1 x1)) (op (op x1 x1) (op x1 x1))) (op x1 x1)) (op (op x1 x1) (op x1 x1)))).trans ((s4_45 (op (op (op (op x1 x1) (op (op x1 x1) (op x0 x0))) (op (op x1 x1) x0)) (op x1 x1)) (op x1 x1) x1) : (op (op (op (op (op (op (op x1 x1) (op (op x1 x1) (op x0 x0))) (op (op x1 x1) x0)) (op x1 x1)) (op (op x1 x1) (op x1 x1))) (op x1 x1)) (op (op x1 x1) (op x1 x1))) = (op x1 x1)))
    have s4_65 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((s4_49 (op (op (op x0 x0) (op (op x0 x0) (op x0 x1))) (op (op x0 x0) x1)) x0).symm : (op x0 x0) = (op (op (op (op (op x0 x0) (op (op x0 x0) (op x0 x1))) (op (op x0 x0) x1)) (op x0 x0)) (op (op x0 x0) (op x0 x0)))).trans ((s4_5 (op x0 x0) x0 x1) : (op (op (op (op (op x0 x0) (op (op x0 x0) (op x0 x1))) (op (op x0 x0) x1)) (op x0 x0)) (op (op x0 x0) (op x0 x0))) = x1))
    exact (((s4_65 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_65 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i2 x3 x1 x2) (op x2 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 x1))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 x1))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x2 x1)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op x0 (op x2 x1)) x1 x2) x0 (e4 x1 x2 (op x0 (op x2 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) (op x2 x1)) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (i2 x0 x1 x2) (op x2 x1)) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e5 x0 x2 x1) : (i2 (op x0 (op x1 x2)) x2 x1) = x0)
  have e14 : ∀ (x0 x1 x2 : M), (op (i2 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 (i1 x1 x2) x2) h)) (e7 x2 x1).symm) : (op (i2 x0 (i1 x1 x2) x2) x1) = (op (i2 x0 (i1 x1 x2) x2) (op x2 (i1 x1 x2)))).trans ((e9 x0 (i1 x1 x2) x2) : (op (i2 x0 (i1 x1 x2) x2) (op x2 (i1 x1 x2))) = x0))
  obtain ⟨d1, e21⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i2 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i2 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e21 x0 x1)) : (op (d1 x0 x1) x1) = (op (i2 x0 (i1 x1 x0) x0) x1)).trans ((e14 x0 x1 x0) : (op (i2 x0 (i1 x1 x0) x0) x1) = x0))
  obtain ⟨d2, e68⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e68 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e73 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 (op x1 (op (op x3 x0) (op x0 x0))))) (op x0 (op (op x3 x0) (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op x0 (op x1 h))) (op x0 h)), (e6 x0 x1 h)⟩) (op (op x0 (op x0 (op x1 (op (op x3 x0) (op x0 x0))))) (op x0 (op (op x3 x0) (op x0 x0)))) x3 (e6 x0 x1 (op (op x3 x0) (op x0 x0)))
  obtain ⟨d3, e74⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x1 (op x0 x0))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 x0))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e75 : ∀ (x0 x1 : M), (op (op x0 (op x0 (op x1 x1))) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e74 x1 x0).symm : (op (op x0 (op x0 (op x1 x1))) (op x0 x1)) = (d3 x1 x0))
  have e77 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((e74 (op (op x0 x1) (op x1 x1)) x1) : (d3 (op (op x0 x1) (op x1 x1)) x1) = (op (op x1 (op x1 (op (op (op x0 x1) (op x1 x1)) (op (op x0 x1) (op x1 x1))))) (op x1 (op (op x0 x1) (op x1 x1))))).trans ((e73 x1 (op (op x0 x1) (op x1 x1)) x0) : (op (op x1 (op x1 (op (op (op x0 x1) (op x1 x1)) (op (op x0 x1) (op x1 x1))))) (op x1 (op (op x0 x1) (op x1 x1)))) = x0))
  have e94 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d2 x1 x0)) := fun x0 x1 => (((e8 (d2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d2 x1 x0))) (e70 x1 x0)) : (i1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0)) = (i1 x1 (d2 x1 x0))))
  obtain ⟨d4, e117⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e118 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e117 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d4 x0 x1))
  have e124 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) = (d3 x2 x0) := fun x0 x1 x2 => (((e77 (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0).symm : (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) = (d3 (op (op (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e6 x0 x1 x2)) : (d3 (op (op (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x0) (op x0 x0)) x0) = (d3 x2 x0)))
  have e136 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d4 (d1 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e23 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (d1 x0 x1) x1) (op x1 x1))).trans ((e118 (d1 x0 x1) x1) : (op (op (d1 x0 x1) x1) (op x1 x1)) = (d4 (d1 x0 x1) x1)))
  have e158 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x1))) = (i2 (d3 x1 x0) x1 x0) := fun x0 x1 => (((e10 (op x0 (op x0 (op x1 x1))) x0 x1).symm : (op x0 (op x0 (op x1 x1))) = (i2 (op (op x0 (op x0 (op x1 x1))) (op x0 x1)) x1 x0)).trans ((congrArg (fun (h : M) => (i2 h x1 x0)) (e75 x0 x1)) : (i2 (op (op x0 (op x0 (op x1 x1))) (op x0 x1)) x1 x0) = (i2 (d3 x1 x0) x1 x0)))
  obtain ⟨d5, e244⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (i1 x0 (d2 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e245 : ∀ (x0 x1 : M), (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1) := fun x0 x1 => ((e244 x0 x1).symm : (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1))
  have e270 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = (d5 x0 x1) := fun x0 x1 => ((((e136 x0 x1).symm : (d4 (d1 x0 x1) x1) = (op x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e94 x1 x0)) : (op x0 (op x1 x1)) = (op x0 (i1 x0 (d2 x0 x1))))).trans ((e245 x0 x1) : (op x0 (i1 x0 (d2 x0 x1))) = (d5 x0 x1)))
  have e2586 : ∀ (x0 x1 : M), (i2 (d3 x0 x1) x0 x1) = (op x1 (d5 x1 x0)) := fun x0 x1 => ((((e158 x1 x0).symm : (i2 (d3 x0 x1) x0 x1) = (op x1 (op x1 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e136 x1 x0)) : (op x1 (op x1 (op x0 x0))) = (op x1 (d4 (d1 x1 x0) x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e270 x1 x0)) : (op x1 (d4 (d1 x1 x0) x0)) = (op x1 (d5 x1 x0))))
  have e3250 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 x2))) = (op x0 (d5 x0 x2)) := fun x0 x1 x2 => ((((e10 (op x0 (op x0 (op x1 x2))) x0 x2).symm : (op x0 (op x0 (op x1 x2))) = (i2 (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x2 x0)).trans ((congrArg (fun (h : M) => (i2 h x2 x0)) (e124 x0 x1 x2)) : (i2 (op (op x0 (op x0 (op x1 x2))) (op x0 x2)) x2 x0) = (i2 (d3 x2 x0) x2 x0))).trans ((e2586 x2 x0) : (i2 (d3 x2 x0) x2 x0) = (op x0 (d5 x0 x2))))
  have e3290 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d5 x0 x2) := fun x0 x1 x2 => ((((e8 x0 (op x0 (op x1 x2))).symm : (op x0 (op x1 x2)) = (i1 (op x0 (op x0 (op x1 x2))) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e3250 x0 x1 x2)) : (i1 (op x0 (op x0 (op x1 x2))) x0) = (i1 (op x0 (d5 x0 x2)) x0))).trans ((e8 x0 (d5 x0 x2)) : (i1 (op x0 (d5 x0 x2)) x0) = (d5 x0 x2)))
  have e3325 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d5 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e23 x1 x2).symm) : (op x0 x1) = (op x0 (op (d1 x1 x2) x2))).trans ((e3290 x0 (d1 x1 x2) x2) : (op x0 (op (d1 x1 x2) x2)) = (d5 x0 x2)))
  have e3386 : ∀ (x0 x1 x2 : M), (d5 x0 x1) = x2 := fun x0 x1 x2 => (((e3325 x0 (i1 x2 x0) x1).symm : (d5 x0 x1) = (op x0 (i1 x2 x0))).trans ((e7 x0 x2) : (op x0 (i1 x2 x0)) = x2))
  intro ua ub
  exact (e3386 ua ua ua).symm.trans (e3386 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 x0))) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

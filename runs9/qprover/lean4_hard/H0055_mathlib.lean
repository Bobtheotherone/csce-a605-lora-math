import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x1 x0))) x0) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x1 x0))) x0) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op (op c900 c911) (op c910 c900))) c900) = (op (op c910 (op (op c901 c911) (op c910 c901))) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) (op x0 x1))) x1) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x2) (op x0 x1))) x1) x0) = x1)
    have s2_4 : (op (op c910 (op (op c900 c911) (op c910 c900))) c900) = (op (op c910 (op (op c901 c911) (op c910 c901))) c901) := (hyp : (op (op c910 (op (op c900 c911) (op c910 c900))) c900) = (op (op c910 (op (op c901 c911) (op c910 c901))) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op c910 (op (op c900 c911) (op c910 c900))) c900) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s2_4) : (op (op (op c910 (op (op c900 c911) (op c910 c900))) c900) c910) = (op (op (op c910 (op (op c901 c911) (op c910 c901))) c901) c910))).trans ((s2_3 c910 c901 c911) : (op (op (op c910 (op (op c901 c911) (op c910 c901))) c901) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op (op (i1 x3 x1 x2) x2) (op x1 (i1 x3 x1 x2)))) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op (op x0 x2) (op x1 x0))) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op (op x0 x2) (op x1 x0))) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c911 (op (op c910 c900) (op c911 c910))) c910) = (op (op c911 (op (op c910 c901) (op c911 c910))) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) (op x0 x1))) x1) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x2) (op x0 x1))) x1) x0) = x1)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (i1 x1 x0 x2) x2) (op x0 (i1 x1 x0 x2)))) (i1 x1 x0 x2)) = x1 := fun x0 x1 x2 => ((e2 x0 x2 x1) : (op (op x0 (op (op (i1 x1 x0 x2) x2) (op x0 (i1 x1 x0 x2)))) (i1 x1 x0 x2)) = x1)
    have s4_11 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op x0 x1) := fun x0 x1 x2 => (((s4_5 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op (op (op x1 (op (op (i1 x0 x1 x2) x2) (op x1 (i1 x0 x1 x2)))) (i1 x0 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (s4_6 x1 x0 x2)) : (op (op (op x1 (op (op (i1 x0 x1 x2) x2) (op x1 (i1 x0 x1 x2)))) (i1 x0 x1 x2)) x1) = (op x0 x1)))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) x2) (op x0 (op x1 x0)))) (op x1 x0)) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op x0 (op (op (op x1 x0) x2) (op x0 (op x1 x0)))) h)) (s4_11 x1 x0 x2).symm) : (op (op x0 (op (op (op x1 x0) x2) (op x0 (op x1 x0)))) (op x1 x0)) = (op (op x0 (op (op (op x1 x0) x2) (op x0 (op x1 x0)))) (i1 x1 x0 x2))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op (op x1 x0) x2) (op x0 h))) (i1 x1 x0 x2))) (s4_11 x1 x0 x2).symm) : (op (op x0 (op (op (op x1 x0) x2) (op x0 (op x1 x0)))) (i1 x1 x0 x2)) = (op (op x0 (op (op (op x1 x0) x2) (op x0 (i1 x1 x0 x2)))) (i1 x1 x0 x2)))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op h x2) (op x0 (i1 x1 x0 x2)))) (i1 x1 x0 x2))) (s4_11 x1 x0 x2).symm) : (op (op x0 (op (op (op x1 x0) x2) (op x0 (i1 x1 x0 x2)))) (i1 x1 x0 x2)) = (op (op x0 (op (op (i1 x1 x0 x2) x2) (op x0 (i1 x1 x0 x2)))) (i1 x1 x0 x2)))).trans ((s4_6 x0 x1 x2) : (op (op x0 (op (op (i1 x1 x0 x2) x2) (op x0 (i1 x1 x0 x2)))) (i1 x1 x0 x2)) = x1))
    have s4_15 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x1) x0)) (s4_12 x1 x0 x0).symm) : (op (op (op x0 x0) x1) x0) = (op (op (op x0 (op (op x1 (op (op (op x0 x1) x0) (op x1 (op x0 x1)))) (op x0 x1))) x1) x0)).trans ((s4_5 x0 x1 (op (op (op x0 x1) x0) (op x1 (op x0 x1)))) : (op (op (op x0 (op (op x1 (op (op (op x0 x1) x0) (op x1 (op x0 x1)))) (op x0 x1))) x1) x0) = x1))
    have s4_16 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) (op x1 x0))) (s4_12 (op x1 x0) x0 x0).symm) : (op (op x0 x0) (op x1 x0)) = (op (op x0 (op (op (op x1 x0) (op (op (op x0 (op x1 x0)) x0) (op (op x1 x0) (op x0 (op x1 x0))))) (op x0 (op x1 x0)))) (op x1 x0))).trans ((s4_12 x0 x1 (op (op (op x0 (op x1 x0)) x0) (op (op x1 x0) (op x0 (op x1 x0))))) : (op (op x0 (op (op (op x1 x0) (op (op (op x0 (op x1 x0)) x0) (op (op x1 x0) (op x0 (op x1 x0))))) (op x0 (op x1 x0)))) (op x1 x0)) = x1))
    have s4_29 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x0 x0))) (s4_16 x0 x0).symm) : (op (op x0 x1) (op x0 x0)) = (op (op (op (op x0 x0) (op x0 x0)) x1) (op x0 x0))).trans ((s4_15 (op x0 x0) x1) : (op (op (op (op x0 x0) (op x0 x0)) x1) (op x0 x0)) = x1))
    have s4_30 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 (op x0 x0)))) (s4_16 x0 x0).symm) : (op x0 (op x1 (op x0 x0))) = (op (op (op x0 x0) (op x0 x0)) (op x1 (op x0 x0)))).trans ((s4_16 (op x0 x0) x1) : (op (op (op x0 x0) (op x0 x0)) (op x1 (op x0 x0))) = x1))
    have s4_34 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s4_29 x0 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op x0 x1) (op x0 x0))) x0) x0)).trans ((s4_5 x0 x0 x1) : (op (op (op x0 (op (op x0 x1) (op x0 x0))) x0) x0) = x0))
    have s4_59 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_30 x1 x0).symm) : (op (op x0 x1) x1) = (op (op (op x1 (op x0 (op x1 x1))) x1) x1)).trans ((s4_34 x1 (op x0 (op x1 x1))) : (op (op (op x1 (op x0 (op x1 x1))) x1) x1) = x1))
    have s4_62 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s4_5 x1 x0 x0).symm) : (op x0 x1) = (op (op (op (op x1 (op (op x0 x0) (op x1 x0))) x0) x1) x1)).trans ((s4_59 (op (op x1 (op (op x0 x0) (op x1 x0))) x0) x1) : (op (op (op (op x1 (op (op x0 x0) (op x1 x0))) x0) x1) x1) = x1))
    have s4_73 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((s4_62 x1 x0).symm : x0 = (op x1 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (s4_62 x0 x1).symm) : (op x1 x0) = (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (s4_62 x0 x0).symm) : (op (op x0 x1) x0) = (op (op (op x0 x0) x1) x0))).trans ((s4_15 x0 x1) : (op (op (op x0 x0) x1) x0) = x1))
    exact (((s4_73 c900 c900).symm : c900 = c900).trans ((s4_73 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (op (op x1 (i2 x3 x1 x2)) (op x2 x1))) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 (op (op x1 x0) (op x2 x1))) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 (op (op x1 x0) (op x2 x1))) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have j12 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s12_13 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) (op x0 x1))) x1) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x2) (op x0 x1))) x1) x0) = x1)
    have s12_16 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 (i2 x2 x1 x0)) (op x0 x1))) x1) = x2 := fun x0 x1 x2 => ((e4 x1 x0 x2) : (op (op x0 (op (op x1 (i2 x2 x1 x0)) (op x0 x1))) x1) = x2)
    have s12_38 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s12_16 x1 x2 x0).symm) : (op x0 x1) = (op (op (op x1 (op (op x2 (i2 x0 x2 x1)) (op x1 x2))) x2) x1)).trans ((s12_13 x1 x2 (i2 x0 x2 x1)) : (op (op (op x1 (op (op x2 (i2 x0 x2 x1)) (op x1 x2))) x2) x1) = x2))
    exact (((s12_38 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s12_38 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i6, e12⟩ : ∃ i6 : M → M → M, ∀ (x1 x2 : M), (op (op (i6 x2 x1) (i6 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j12 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j12 x1 a b h) x2)⟩
  have e13 : ∀ (x0 x1 : M), (i6 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => j12 x1 (i6 (op (op x0 x0) x1) x1) x0 (e12 x1 (op (op x0 x0) x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) (op x0 x1))) x1) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x2) (op x0 x1))) x1) x0) = x1)
  have e26 : ∀ (x0 x1 : M), (i6 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => ((e13 x0 x1) : (i6 (op (op x0 x0) x1) x1) = x0)
  have e53 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op x3 x0) x2) (op x0 (op x3 x0)))) (op x3 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h x2) (op x0 h))) h), (e14 x0 h x2)⟩) (op (op x0 (op (op (op x3 x0) x2) (op x0 (op x3 x0)))) (op x3 x0)) x3 (e14 x0 (op x3 x0) x2)
  obtain ⟨d2, e54⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op (op x0 x0) (op x1 x0))) x0) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) (op x1 x0))) x0), fun x0 x1 => rfl⟩
  have e55 : ∀ (x0 x1 : M), (op (op x0 (op (op x1 x1) (op x0 x1))) x1) = (d2 x1 x0) := fun x0 x1 => ((e54 x1 x0).symm : (op (op x0 (op (op x1 x1) (op x0 x1))) x1) = (d2 x1 x0))
  have e57 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e54 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x1 (op x0 x1)))) (op x0 x1))).trans ((e53 x1 (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x1 (op x0 x1)))) (op x0 x1)) = x0))
  have e100 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op x0 h) x1) x0)) (e57 x0 x1).symm) : (op (op (op x0 x0) x1) x0) = (op (op (op x0 (d2 (op x0 x1) x1)) x1) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x1) x0)) (e55 x1 (op x0 x1)).symm) : (op (op (op x0 (d2 (op x0 x1) x1)) x1) x0) = (op (op (op x0 (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x1 (op x0 x1)))) (op x0 x1))) x1) x0))).trans ((e14 x0 x1 (op (op (op x0 x1) (op x0 x1)) (op x1 (op x0 x1)))) : (op (op (op x0 (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x1 (op x0 x1)))) (op x0 x1))) x1) x0) = x1))
  have e106 : ∀ (x0 x2 : M), (op (op x0 x0) (op x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) h), (e100 x0 h)⟩) (op (op x0 x0) (op x2 x0)) x2 (e100 x0 (op x2 x0))
  have e107 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = x1 := fun x0 x1 => ((e106 x0 x1) : (op (op x0 x0) (op x1 x0)) = x1)
  have e127 : ∀ (x0 x1 : M), (i6 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i6 h (op x0 x1))) (e107 x1 x0).symm) : (i6 x0 (op x0 x1)) = (i6 (op (op x1 x1) (op x0 x1)) (op x0 x1))).trans ((e26 x1 (op x0 x1)) : (i6 (op (op x1 x1) (op x0 x1)) (op x0 x1)) = x1))
  have e139 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (op x1 x0)) := fun x0 x1 => (((e57 (op x0 x0) (op x1 x0)).symm : (op x0 x0) = (d2 (op (op x0 x0) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e107 x0 x1)) : (d2 (op (op x0 x0) (op x1 x0)) (op x1 x0)) = (d2 x1 (op x1 x0))))
  have e140 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x0 x0))) (e107 x0 x0).symm) : (op (op x0 x1) (op x0 x0)) = (op (op (op (op x0 x0) (op x0 x0)) x1) (op x0 x0))).trans ((e100 (op x0 x0) x1) : (op (op (op (op x0 x0) (op x0 x0)) x1) (op x0 x0)) = x1))
  have e226 : ∀ (x0 x1 : M), (i6 x0 (d2 x1 (op x1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i6 x0 h)) (e139 x0 x1).symm) : (i6 x0 (d2 x1 (op x1 x0))) = (i6 x0 (op x0 x0))).trans ((e127 x0 x0) : (i6 x0 (op x0 x0)) = x0))
  have e245 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e140 x0 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op x0 x1) (op x0 x0))) x0) x0)).trans ((e14 x0 x0 x1) : (op (op (op x0 (op (op x0 x1) (op x0 x0))) x0) x0) = x0))
  have e450 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e127 x1 x0).symm : x0 = (i6 x1 (op x1 x0))).trans ((congrArg (fun (h : M) => (i6 x1 h)) (e57 (op x1 x0) x1).symm) : (i6 x1 (op x1 x0)) = (i6 x1 (d2 (op (op x1 x0) x1) x1)))).trans ((congrArg (fun (h : M) => (i6 x1 (d2 (op (op x1 x0) x1) h))) (e245 x1 x0).symm) : (i6 x1 (d2 (op (op x1 x0) x1) x1)) = (i6 x1 (d2 (op (op x1 x0) x1) (op (op (op x1 x0) x1) x1))))).trans ((e226 x1 (op (op x1 x0) x1)) : (i6 x1 (d2 (op (op x1 x0) x1) (op (op (op x1 x0) x1) x1))) = x1))
  intro ua ub
  exact (e450 ua ua).symm.trans (e450 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x1 x0))) x0) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

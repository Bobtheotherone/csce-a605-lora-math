import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2)
    have s2_4 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 c911) c900) c910) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op h c910) c910) (op c910 c910))) s2_4) : (op (op (op (op (op c910 c911) c900) c910) c910) (op c910 c910)) = (op (op (op (op (op c910 c911) c901) c910) c910) (op c910 c910)))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 c911) c901) c910) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 x2) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 x2) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) c910) = (op (op c911 c901) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op x0 x1) (i1 x2 x0 x1)) = x2)
    have s4_8 : (op (op c911 c900) c910) = (op (op c911 c901) c910) := (hyp : (op (op c911 c900) c910) = (op (op c911 c901) c910))
    have s4_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (i1 x1 (op x2 x3) (i1 x0 x2 x3)))) (s4_6 x2 x3 x0).symm) : (op x0 (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3)))).trans ((s4_6 (op x2 x3) (i1 x0 x2 x3) x1) : (op (op (op x2 x3) (i1 x0 x2 x3)) (i1 x1 (op x2 x3) (i1 x0 x2 x3))) = x1))
    have s4_34 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x2) (op x2 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) x2) x2) (op x2 x2))) (s4_9 x2 x0 x0 x0).symm) : (op (op (op (op x0 x1) x2) x2) (op x2 x2)) = (op (op (op (op (op x2 (i1 x0 (op x0 x0) (i1 x2 x0 x0))) x1) x2) x2) (op x2 x2))).trans ((s4_5 x2 (i1 x0 (op x0 x0) (i1 x2 x0 x0)) x1) : (op (op (op (op (op x2 (i1 x0 (op x0 x0) (i1 x2 x0 x0))) x1) x2) x2) (op x2 x2)) = x1))
    have s4_44 : c900 = c901 := ((((s4_34 c911 c900 c910).symm : c900 = (op (op (op (op c911 c900) c910) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (op c910 c910))) s4_8) : (op (op (op (op c911 c900) c910) c910) (op c910 c910)) = (op (op (op (op c911 c901) c910) c910) (op c910 c910)))).trans ((s4_34 c911 c901 c910) : (op (op (op (op c911 c901) c910) c910) (op c910 c910)) = c901))
    exact (s4_44 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i2 x3 x1 x2)) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op (op (op c900 c911) c910) c900) c900) = (op (op (op (op c901 c911) c910) c901) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2)
    have s8_12 : ∀ (x0 x1 x2 : M), (op (op x0 (i2 x1 x2 x0)) x2) = x1 := fun x0 x1 x2 => ((e4 x2 x0 x1) : (op (op x0 (i2 x1 x2 x0)) x2) = x1)
    have s8_77 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) (op x1 x1))) (s8_12 x1 x0 x2).symm) : (op (op (op x0 x1) x1) (op x1 x1)) = (op (op (op (op (op x1 (i2 x0 x2 x1)) x2) x1) x1) (op x1 x1))).trans ((s8_9 x1 (i2 x0 x2 x1) x2) : (op (op (op (op (op x1 (i2 x0 x2 x1)) x2) x1) x1) (op x1 x1)) = x2))
    exact (((s8_77 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) (op c900 c900))).trans ((s8_77 c900 c900 c901) : (op (op (op c900 c900) c900) (op c900 c900)) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (op (i4 x3 x1 x2) x2) x1) (i4 x3 x1 x2)) (i4 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x0 x2) x1) x0) x0)) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x0 x2) x1) x0) x0)) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op (op (op (op x0 x2) x1) x0) x0) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op (op (op (op x0 x2) x1) x0) x0) x1 x2) x0 (e8 x1 x2 (op (op (op (op x0 x2) x1) x0) x0))
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2)
  have e13 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e2 x0 x1 x2) : (op (op x0 x1) (i1 x2 x0 x1)) = x2)
  have e14 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 x1) x2) x0 x1) = x2)
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (i2 x1 x2 x0)) x2) = x1 := fun x0 x1 x2 => ((e4 x2 x0 x1) : (op (op x0 (i2 x1 x2 x0)) x2) = x1)
  have e20 : ∀ (x0 x1 x2 : M), (i4 (op (op (op (op x0 x1) x2) x0) x0) x2 x1) = x0 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (i4 (op (op (op (op x0 x1) x2) x0) x0) x2 x1) = x0)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (i2 x0 x1 x0)) := ⟨fun x0 x1 => (op x0 (i2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e28 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x0 (i2 x0 x1 x0)) x1)).trans ((e15 x0 x0 x1) : (op (op x0 (i2 x0 x1 x0)) x1) = x0))
  have e35 : ∀ (x0 x1 x2 : M), (i1 x0 x1 (i2 x0 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 (i2 x0 x2 x1))) (e15 x1 x0 x2).symm) : (i1 x0 x1 (i2 x0 x2 x1)) = (i1 (op (op x1 (i2 x0 x2 x1)) x2) x1 (i2 x0 x2 x1))).trans ((e14 x1 (i2 x0 x2 x1) x2) : (i1 (op (op x1 (i2 x0 x2 x1)) x2) x1 (i2 x0 x2 x1)) = x2))
  have e56 : ∀ (x0 x1 x3 : M), (i2 x0 (i1 x0 x1 x3) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 x0 x1 h)) (fun (h : M) => ⟨(i2 x0 h x1), (e35 x0 x1 h)⟩) (i2 x0 (i1 x0 x1 x3) x1) x3 (e35 x0 x1 (i1 x0 x1 x3))
  have e57 : ∀ (x0 x1 x2 : M), (i2 x0 (i1 x0 x1 x2) x1) = x2 := fun x0 x1 x2 => ((e56 x0 x1 x2) : (i2 x0 (i1 x0 x1 x2) x1) = x2)
  obtain ⟨d3, e195⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op (op x0 x1) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 x1) x2) x0), fun x0 x1 x2 => rfl⟩
  have e196 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e195 x0 x1 x2).symm : (op (op (op x0 x1) x2) x0) = (d3 x0 x1 x2))
  have e207 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (i1 x2 x0 x1)) = (op x2 x0) := fun x0 x1 x2 => (((e196 x0 x1 (i1 x2 x0 x1)).symm : (d3 x0 x1 (i1 x2 x0 x1)) = (op (op (op x0 x1) (i1 x2 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e13 x0 x1 x2)) : (op (op (op x0 x1) (i1 x2 x0 x1)) x0) = (op x2 x0)))
  have e210 : ∀ (x0 x1 x2 : M), (i1 (d3 x0 x1 x2) (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x1) x2)) (e196 x0 x1 x2).symm) : (i1 (d3 x0 x1 x2) (op x0 x1) x2) = (i1 (op (op (op x0 x1) x2) x0) (op x0 x1) x2)).trans ((e14 (op x0 x1) x2 x0) : (i1 (op (op (op x0 x1) x2) x0) (op x0 x1) x2) = x0))
  have e229 : ∀ (x0 x1 x2 : M), (d3 x0 (i2 x1 x2 x0) x2) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 x0 (i2 x1 x2 x0) h)) (e35 x1 x0 x2).symm) : (d3 x0 (i2 x1 x2 x0) x2) = (d3 x0 (i2 x1 x2 x0) (i1 x1 x0 (i2 x1 x2 x0)))).trans ((e207 x0 (i2 x1 x2 x0) x1) : (d3 x0 (i2 x1 x2 x0) (i1 x1 x0 (i2 x1 x2 x0))) = (op x1 x0)))
  have e234 : ∀ (x0 x1 x2 : M), (i2 (d3 x0 x1 x2) x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d3 x0 x1 x2) h (op x0 x1))) (e210 x0 x1 x2).symm) : (i2 (d3 x0 x1 x2) x0 (op x0 x1)) = (i2 (d3 x0 x1 x2) (i1 (d3 x0 x1 x2) (op x0 x1) x2) (op x0 x1))).trans ((e57 (d3 x0 x1 x2) (op x0 x1) x2) : (i2 (d3 x0 x1 x2) (i1 (d3 x0 x1 x2) (op x0 x1) x2) (op x0 x1)) = x2))
  have e258 : ∀ (x0 x1 x3 : M), (d3 x0 x1 (i2 x3 x0 (op x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 h x0 (op x0 x1))) (fun (h : M) => ⟨(d3 x0 x1 h), (e234 x0 x1 h)⟩) (d3 x0 x1 (i2 x3 x0 (op x0 x1))) x3 (e234 x0 x1 (i2 x3 x0 (op x0 x1)))
  have e259 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (i2 x2 x0 (op x0 x1))) = x2 := fun x0 x1 x2 => ((e258 x0 x1 x2) : (d3 x0 x1 (i2 x2 x0 (op x0 x1))) = x2)
  have e881 : ∀ (x0 x1 x2 : M), (i4 (op (d3 x0 x1 x2) x0) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op h x0) x2 x1)) (e196 x0 x1 x2).symm) : (i4 (op (d3 x0 x1 x2) x0) x2 x1) = (i4 (op (op (op (op x0 x1) x2) x0) x0) x2 x1)).trans ((e20 x0 x1 x2) : (i4 (op (op (op (op x0 x1) x2) x0) x0) x2 x1) = x0))
  have e886 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x1) x1) x2 (i2 x0 x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op h x1) x2 (i2 x0 x2 x1))) (e229 x1 x0 x2).symm) : (i4 (op (op x0 x1) x1) x2 (i2 x0 x2 x1)) = (i4 (op (d3 x1 (i2 x0 x2 x1) x2) x1) x2 (i2 x0 x2 x1))).trans ((e881 x1 (i2 x0 x2 x1) x2) : (i4 (op (d3 x1 (i2 x0 x2 x1) x2) x1) x2 (i2 x0 x2 x1)) = x1))
  have e887 : ∀ (x0 x1 x2 : M), (i4 (op x0 x1) (i2 x0 x1 (op x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op h x1) (i2 x0 x1 (op x1 x2)) x2)) (e259 x1 x2 x0).symm) : (i4 (op x0 x1) (i2 x0 x1 (op x1 x2)) x2) = (i4 (op (d3 x1 x2 (i2 x0 x1 (op x1 x2))) x1) (i2 x0 x1 (op x1 x2)) x2)).trans ((e881 x1 x2 (i2 x0 x1 (op x1 x2))) : (i4 (op (d3 x1 x2 (i2 x0 x1 (op x1 x2))) x1) (i2 x0 x1 (op x1 x2)) x2) = x1))
  have e932 : ∀ (x0 x1 x2 : M), (i4 (op x0 x1) x2 (i2 (d1 x0 x1) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op h x1) x2 (i2 (d1 x0 x1) x2 x1))) (e30 x0 x1).symm) : (i4 (op x0 x1) x2 (i2 (d1 x0 x1) x2 x1)) = (i4 (op (op (d1 x0 x1) x1) x1) x2 (i2 (d1 x0 x1) x2 x1))).trans ((e886 (d1 x0 x1) x1 x2) : (i4 (op (op (d1 x0 x1) x1) x1) x2 (i2 (d1 x0 x1) x2 x1)) = x1))
  have e945 : ∀ (x0 x1 x2 : M), (i4 x0 (i2 (d1 x0 x1) x1 (op x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i2 (d1 x0 x1) x1 (op x1 x2)) x2)) (e30 x0 x1).symm) : (i4 x0 (i2 (d1 x0 x1) x1 (op x1 x2)) x2) = (i4 (op (d1 x0 x1) x1) (i2 (d1 x0 x1) x1 (op x1 x2)) x2)).trans ((e887 (d1 x0 x1) x1 x2) : (i4 (op (d1 x0 x1) x1) (i2 (d1 x0 x1) x1 (op x1 x2)) x2) = x1))
  have e959 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (i2 (d1 (d1 x0 x2) x2) x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x1 (i2 (d1 (d1 x0 x2) x2) x1 x2))) (e30 x0 x2).symm) : (i4 x0 x1 (i2 (d1 (d1 x0 x2) x2) x1 x2)) = (i4 (op (d1 x0 x2) x2) x1 (i2 (d1 (d1 x0 x2) x2) x1 x2))).trans ((e932 (d1 x0 x2) x2 x1) : (i4 (op (d1 x0 x2) x2) x1 (i2 (d1 (d1 x0 x2) x2) x1 x2)) = x2))
  have e967 : ∀ (x0 x2 x3 : M), (i2 (d1 x0 (i4 x0 x3 x2)) (i4 x0 x3 x2) (op (i4 x0 x3 x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i4 x0 h x2)) (fun (h : M) => ⟨(i2 (d1 x0 h) h (op h x2)), (e945 x0 h x2)⟩) (i2 (d1 x0 (i4 x0 x3 x2)) (i4 x0 x3 x2) (op (i4 x0 x3 x2) x2)) x3 (e945 x0 (i4 x0 x3 x2) x2)
  obtain ⟨d6, e968⟩ : ∃ d6 : M → M → M → M, ∀ (x0 x1 x2 : M), (d6 x0 x1 x2) = (i2 (d1 x1 x0) x0 (op x0 x2)) := ⟨fun x0 x1 x2 => (i2 (d1 x1 x0) x0 (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e969 : ∀ (x0 x1 x2 : M), (i2 (d1 x0 x1) x1 (op x1 x2)) = (d6 x1 x0 x2) := fun x0 x1 x2 => ((e968 x1 x0 x2).symm : (i2 (d1 x0 x1) x1 (op x1 x2)) = (d6 x1 x0 x2))
  have e971 : ∀ (x0 x1 x2 : M), (d6 (i4 x0 x1 x2) x0 x2) = x1 := fun x0 x1 x2 => (((e968 (i4 x0 x1 x2) x0 x2) : (d6 (i4 x0 x1 x2) x0 x2) = (i2 (d1 x0 (i4 x0 x1 x2)) (i4 x0 x1 x2) (op (i4 x0 x1 x2) x2))).trans ((e967 x0 x2 x1) : (i2 (d1 x0 (i4 x0 x1 x2)) (i4 x0 x1 x2) (op (i4 x0 x1 x2) x2)) = x1))
  have e1001 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (d6 x0 x2 x1)) = (d1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 x0 x1 h)) (e969 x2 x0 x1).symm) : (d3 x0 x1 (d6 x0 x2 x1)) = (d3 x0 x1 (i2 (d1 x2 x0) x0 (op x0 x1)))).trans ((e259 x0 x1 (d1 x2 x0)) : (d3 x0 x1 (i2 (d1 x2 x0) x0 (op x0 x1))) = (d1 x2 x0)))
  have e1091 : ∀ (x0 x1 x2 : M), (d6 x0 x1 (i2 (d1 (d1 x1 x0) x0) x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 h x1 (i2 (d1 (d1 x1 x0) x0) x2 x0))) (e959 x1 x2 x0).symm) : (d6 x0 x1 (i2 (d1 (d1 x1 x0) x0) x2 x0)) = (d6 (i4 x1 x2 (i2 (d1 (d1 x1 x0) x0) x2 x0)) x1 (i2 (d1 (d1 x1 x0) x0) x2 x0))).trans ((e971 x1 x2 (i2 (d1 (d1 x1 x0) x0) x2 x0)) : (d6 (i4 x1 x2 (i2 (d1 (d1 x1 x0) x0) x2 x0)) x1 (i2 (d1 (d1 x1 x0) x0) x2 x0)) = x2))
  obtain ⟨d8, e1373⟩ : ∃ d8 : M → M → M → M, ∀ (x0 x1 x2 : M), (d8 x0 x1 x2) = (i2 (d1 (d1 x2 x1) x1) x0 x1) := ⟨fun x0 x1 x2 => (i2 (d1 (d1 x2 x1) x1) x0 x1), fun x0 x1 x2 => rfl⟩
  have e1375 : ∀ (x0 x1 x2 : M), (d6 x0 x1 (d8 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 x0 x1 h)) (e1373 x2 x0 x1)) : (d6 x0 x1 (d8 x2 x0 x1)) = (d6 x0 x1 (i2 (d1 (d1 x1 x0) x0) x2 x0))).trans ((e1091 x0 x1 x2) : (d6 x0 x1 (i2 (d1 (d1 x1 x0) x0) x2 x0)) = x2))
  have e1381 : ∀ (x0 x1 x2 : M), (d3 x0 (d8 x1 x0 x2) x1) = (d1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 x0 (d8 x1 x0 x2) h)) (e1375 x0 x2 x1).symm) : (d3 x0 (d8 x1 x0 x2) x1) = (d3 x0 (d8 x1 x0 x2) (d6 x0 x2 (d8 x1 x0 x2)))).trans ((e1001 x0 (d8 x1 x0 x2) x2) : (d3 x0 (d8 x1 x0 x2) (d6 x0 x2 (d8 x1 x0 x2))) = (d1 x2 x0)))
  have e3912 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1 x2) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x0) (op x0 x0))) (e196 x0 x1 x2).symm) : (op (op (d3 x0 x1 x2) x0) (op x0 x0)) = (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0))).trans ((e12 x0 x1 x2) : (op (op (op (op (op x0 x1) x2) x0) x0) (op x0 x0)) = x2))
  have e3942 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h (op x1 x1))) (e30 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (d1 x0 x1) x1) (op x1 x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e1381 x1 x2 x0).symm) : (op (op (d1 x0 x1) x1) (op x1 x1)) = (op (op (d3 x1 (d8 x2 x1 x0) x2) x1) (op x1 x1)))).trans ((e3912 x1 (d8 x2 x1 x0) x2) : (op (op (d3 x1 (d8 x2 x1 x0) x2) x1) (op x1 x1)) = x2))
  intro ua ub
  exact (e3942 ua ua ua).symm.trans (e3942 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

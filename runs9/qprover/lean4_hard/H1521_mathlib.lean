import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x1 (op x1 x2)) x3) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x1 (op x1 x2)) x3) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x2)) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x2)) x3) x0))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c900)) (op (op (op c910 (op c910 c900)) c900) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op (op c910 (op c910 c900)) c900) c910)))) s2_4) : (op c910 (op (op c900 (op c910 c900)) (op (op (op c910 (op c910 c900)) c900) c910))) = (op c910 (op (op c901 (op c910 c901)) (op (op (op c910 (op c910 c900)) c900) c910))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op (op c901 (op c910 c901)) (op (op (op c910 (op c910 c900)) c900) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x2)) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x2)) x3) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s4_8 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s4_5 (op x0 (op x0 x0)) x2 x0 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x0)) (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) x0)))).trans ((s4_5 x0 x1 x0 (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x0)) (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) x0))) = x1))
    have s4_20 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s4_6 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s4_17 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s4_29 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_20 c910 c900 c910).symm : (i1 c900 c910) = (op c910 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_8) : (op c910 (op c900 (op c910 c910))) = (op c910 (op c901 (op c910 c910))))).trans ((s4_20 c910 c901 c910) : (op c910 (op c901 (op c910 c910))) = (i1 c901 c910)))
    have s4_32 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (op c910 (i1 c900 c910)))) s4_29) : (op (i1 c900 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op c910 h))) s4_29) : (op (i1 c901 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c901 c910))))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) (op c910 (i1 c901 c910))) = c901))
    exact (s4_32 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x1)) x1) x0 (e4 x1 (op x0 (op x1 x1)))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x2)) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x2)) x3) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s6_12 : (op c900 (op c910 c911)) = (op c901 (op c910 c911)) := (hyp : (op c900 (op c910 c911)) = (op c901 (op c910 c911)))
    have s6_25 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s6_7 (op x0 (op x0 x0)) x2 x0 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x0)) (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) x0)))).trans ((s6_7 x0 x1 x0 (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x0)) (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) x0))) = x1))
    have s6_30 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s6_8 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s6_25 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s6_43 : (i1 c900 c911) = (i1 c901 c911) := ((((s6_30 c911 c900 c910).symm : (i1 c900 c911) = (op c911 (op c900 (op c910 c911)))).trans ((congrArg (fun (h : M) => (op c911 h)) s6_12) : (op c911 (op c900 (op c910 c911))) = (op c911 (op c901 (op c910 c911))))).trans ((s6_30 c911 c901 c910) : (op c911 (op c901 (op c910 c911))) = (i1 c901 c911)))
    have s6_47 : c900 = c901 := (((((s6_8 c900 c911).symm : c900 = (op (i1 c900 c911) (op c911 (i1 c900 c911)))).trans ((congrArg (fun (h : M) => (op h (op c911 (i1 c900 c911)))) s6_43) : (op (i1 c900 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c900 c911))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c911) (op c911 h))) s6_43) : (op (i1 c901 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c901 c911))))).trans ((s6_8 c901 c911) : (op (i1 c901 c911) (op c911 (i1 c901 c911))) = c901))
    exact (s6_47 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i3 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op x0 (op x1 x2)) x1 x2) x0 (e6 x1 x2 (op x0 (op x1 x2)))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x2)) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x2)) x3) x0))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e11 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 x1)) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x1)) x1) = x0)
  have e13 : ∀ (x0 x1 x2 : M), (op (i3 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e6 x1 x2 x0) : (op (i3 x0 x1 x2) (op x1 x2)) = x0)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e7 x0 x1 x2) : (i3 (op x0 (op x1 x2)) x1 x2) = x0)
  have e21 : ∀ (x0 x1 x2 : M), (op (i3 x0 (i2 x1 x2) (op x2 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i3 x0 (i2 x1 x2) (op x2 x2)) h)) (e11 x1 x2).symm) : (op (i3 x0 (i2 x1 x2) (op x2 x2)) x1) = (op (i3 x0 (i2 x1 x2) (op x2 x2)) (op (i2 x1 x2) (op x2 x2)))).trans ((e13 x0 (i2 x1 x2) (op x2 x2)) : (op (i3 x0 (i2 x1 x2) (op x2 x2)) (op (i2 x1 x2) (op x2 x2))) = x0))
  have e22 : ∀ (x0 x1 : M), (i3 x0 x1 x1) = (i2 x0 x1) := fun x0 x1 => (((e12 (i3 x0 x1 x1) x1).symm : (i3 x0 x1 x1) = (i2 (op (i3 x0 x1 x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e13 x0 x1 x1)) : (i2 (op (i3 x0 x1 x1) (op x1 x1)) x1) = (i2 x0 x1)))
  have e29 : ∀ (x0 x1 : M), (i3 x0 x1 (i1 x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1 (i1 x0 x1))) (e9 x0 x1).symm) : (i3 x0 x1 (i1 x0 x1)) = (i3 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1))).trans ((e14 (i1 x0 x1) x1 (i1 x0 x1)) : (i3 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1)) = (i1 x0 x1)))
  have e31 : ∀ (x1 x2 x3 : M), (i3 (op x3 x1) (i2 x1 x2) (op x2 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(i3 h (i2 x1 x2) (op x2 x2)), (e21 h x1 x2)⟩) (i3 (op x3 x1) (i2 x1 x2) (op x2 x2)) x3 (e21 (op x3 x1) x1 x2)
  obtain ⟨d1, e32⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i3 x0 (i2 x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (i3 x0 (i2 x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e34 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e32 x0 x1)) : (op (d1 x0 x1) x1) = (op (i3 x0 (i2 x1 x0) (op x0 x0)) x1)).trans ((e21 x0 x1 x0) : (op (i3 x0 (i2 x1 x0) (op x0 x0)) x1) = x0))
  have e35 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e32 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (i3 (op x0 x1) (i2 x1 (op x0 x1)) (op (op x0 x1) (op x0 x1)))).trans ((e31 x1 (op x0 x1) x0) : (i3 (op x0 x1) (i2 x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) = x0))
  have e45 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (i3 x0 x1 x2) := fun x0 x1 x2 => (((e14 (d1 x0 (op x1 x2)) x1 x2).symm : (d1 x0 (op x1 x2)) = (i3 (op (d1 x0 (op x1 x2)) (op x1 x2)) x1 x2)).trans ((congrArg (fun (h : M) => (i3 h x1 x2)) (e34 x0 (op x1 x2))) : (i3 (op (d1 x0 (op x1 x2)) (op x1 x2)) x1 x2) = (i3 x0 x1 x2)))
  have e125 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (e8 (op x0 (op x0 x0)) x2 x0 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x0)) (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) x0)))).trans ((e8 x0 x1 x0 (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 (op x0 x0)) (op (op x2 (op (op x0 (op x0 x0)) x2)) (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) x0) (op x0 (op x0 x0))))) x0))) = x1))
  have e139 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e9 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((e125 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
  have e177 : ∀ (x0 x1 : M), (i1 (i2 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e139 x1 (i2 x0 x1) x1).symm : (i1 (i2 x0 x1) x1) = (op x1 (op (i2 x0 x1) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e11 x0 x1)) : (op x1 (op (i2 x0 x1) (op x1 x1))) = (op x1 x0)))
  have e187 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e34 x2 x0).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op (d1 x2 x0) x0)))).trans ((e139 x0 x1 (d1 x2 x0)) : (op x0 (op x1 (op (d1 x2 x0) x0))) = (i1 x1 x0)))
  have e203 : ∀ (x0 x1 x2 : M), (i1 x0 (i3 x1 x0 x2)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 x0 h)) (e45 x1 x0 x2).symm) : (i1 x0 (i3 x1 x0 x2)) = (i1 x0 (d1 x1 (op x0 x2)))).trans ((e187 (d1 x1 (op x0 x2)) x0 x2).symm : (i1 x0 (d1 x1 (op x0 x2))) = (op (d1 x1 (op x0 x2)) (op x0 x2)))).trans ((e34 x1 (op x0 x2)) : (op (d1 x1 (op x0 x2)) (op x0 x2)) = x1))
  have e219 : ∀ (x0 x1 : M), (i1 x0 (i2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e22 x1 x0).symm) : (i1 x0 (i2 x1 x0)) = (i1 x0 (i3 x1 x0 x0))).trans ((e203 x0 x1 x0) : (i1 x0 (i3 x1 x0 x0)) = x1))
  have e220 : ∀ (x0 x1 : M), (i1 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e29 x1 x0).symm) : (i1 x0 (i1 x1 x0)) = (i1 x0 (i3 x1 x0 (i1 x1 x0)))).trans ((e203 x0 x1 (i1 x1 x0)) : (i1 x0 (i3 x1 x0 (i1 x1 x0))) = x1))
  have e228 : ∀ (x0 x2 : M), (i2 (i1 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(i2 h x0), (e219 x0 h)⟩) (i2 (i1 x0 x2) x0) x2 (e219 x0 (i1 x0 x2))
  have e229 : ∀ (x0 x1 : M), (i2 (i1 x0 x1) x0) = x1 := fun x0 x1 => ((e228 x0 x1) : (i2 (i1 x0 x1) x0) = x1)
  have e261 : ∀ (x0 x1 : M), (i1 (i2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i2 x0 x1) h)) (e219 x1 x0).symm) : (i1 (i2 x0 x1) x0) = (i1 (i2 x0 x1) (i1 x1 (i2 x0 x1)))).trans ((e220 (i2 x0 x1) x1) : (i1 (i2 x0 x1) (i1 x1 (i2 x0 x1))) = x1))
  have e262 : ∀ (x0 x1 : M), (i1 x0 x1) = (i2 x0 x1) := fun x0 x1 => (((e229 x1 (i1 x0 x1)).symm : (i1 x0 x1) = (i2 (i1 x1 (i1 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e220 x1 x0)) : (i2 (i1 x1 (i1 x0 x1)) x1) = (i2 x0 x1)))
  have e281 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((e177 x0 x0).symm : (op x0 x0) = (i1 (i2 x0 x0) x0)).trans ((e261 x0 x0) : (i1 (i2 x0 x0) x0) = x0))
  have e282 : ∀ (x0 x1 : M), (i2 x0 (i2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i2 x1 x0))) (e261 x1 x0).symm) : (i2 x0 (i2 x1 x0)) = (i2 (i1 (i2 x1 x0) x1) (i2 x1 x0))).trans ((e229 (i2 x1 x0) x1) : (i2 (i1 (i2 x1 x0) x1) (i2 x1 x0)) = x1))
  have e285 : ∀ (x0 x1 : M), (i2 x0 x1) = (d1 x0 x1) := fun x0 x1 => ((((e22 x0 x1).symm : (i2 x0 x1) = (i3 x0 x1 x1)).trans ((e45 x0 x1 x1).symm : (i3 x0 x1 x1) = (d1 x0 (op x1 x1)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e281 x1)) : (d1 x0 (op x1 x1)) = (d1 x0 x1)))
  have e297 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x0)) = x1 := fun x0 x1 => ((((e285 x0 (d1 x1 x0)).symm : (d1 x0 (d1 x1 x0)) = (i2 x0 (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i2 x0 h)) (e285 x1 x0).symm) : (i2 x0 (d1 x1 x0)) = (i2 x0 (i2 x1 x0)))).trans ((e282 x0 x1) : (i2 x0 (i2 x1 x0)) = x1))
  have e300 : ∀ (x0 x1 : M), (op x0 (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x0 x1))) (e297 x1 x0).symm) : (op x0 (d1 x0 x1)) = (op (d1 x1 (d1 x0 x1)) (d1 x0 x1))).trans ((e34 x1 (d1 x0 x1)) : (op (d1 x1 (d1 x0 x1)) (d1 x0 x1)) = x1))
  have e301 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1 x0) := fun x0 x1 => (((e297 x1 (op x0 x1)).symm : (op x0 x1) = (d1 x1 (d1 (op x0 x1) x1))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e35 x0 x1)) : (d1 x1 (d1 (op x0 x1) x1)) = (d1 x1 x0)))
  have e314 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x2 x0) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 h)) (e300 x2 x1).symm) : (op x0 x1) = (op x0 (op x2 (d1 x2 x1)))).trans ((e187 x0 x2 (d1 x2 x1)) : (op x0 (op x2 (d1 x2 x1))) = (i1 x2 x0))).trans ((e262 x2 x0) : (i1 x2 x0) = (i2 x2 x0))).trans ((e285 x2 x0) : (i2 x2 x0) = (d1 x2 x0)))
  have e315 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => (((e301 x1 x0).symm : (d1 x0 x1) = (op x1 x0)).trans ((e314 x1 x0 x2) : (op x1 x0) = (d1 x2 x1)))
  have e319 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e297 x0 x0).symm : x0 = (d1 x0 (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e315 x1 x0 x0).symm) : (d1 x0 (d1 x0 x0)) = (d1 x0 (d1 x1 x0)))).trans ((e297 x0 x1) : (d1 x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e319 ua ua).symm.trans (e319 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x1 (op x1 x2)) x3) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

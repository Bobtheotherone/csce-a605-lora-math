import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op x0 x3)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op x0 x3)) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x0))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x2 x3) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op (op x2 h) x0)))) (s2_3 x1 x3 x0 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op (op x2 x3) x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 (op (op x3 (op x1 x3)) (op (op x0 (op x3 x0)) x1)))) x0)))).trans ((s2_3 x0 x1 x2 (op (op x3 (op x1 x3)) (op (op x0 (op x3 x0)) x1))) : (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 (op (op x3 (op x1 x3)) (op (op x0 (op x3 x0)) x1)))) x0))) = x1))
    have s2_10 : c900 = c901 := ((((s2_9 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c900)) (op (op c900 c900) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c900) c910)))) s2_4) : (op c910 (op (op c900 (op c910 c900)) (op (op c900 c900) c910))) = (op c910 (op (op c901 (op c910 c901)) (op (op c900 c900) c910))))).trans ((s2_9 c910 c901 c900 c900) : (op c910 (op (op c901 (op c910 c901)) (op (op c900 c900) c910))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s4_8 : (op c900 (op c910 c911)) = (op c901 (op c910 c911)) := (hyp : (op c900 (op c910 c911)) = (op c901 (op c910 c911)))
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s4_6 x2 x1).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) x0)))).trans ((s4_5 x0 x1 (i1 x2 x1) (i1 x2 x1)) : (op x0 (op (op x1 (op x0 x1)) (op (op (i1 x2 x1) (op x1 (i1 x2 x1))) x0))) = x1))
    have s4_21 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s4_6 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s4_14 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s4_30 : (i1 c900 c911) = (i1 c901 c911) := ((((s4_21 c911 c900 c910).symm : (i1 c900 c911) = (op c911 (op c900 (op c910 c911)))).trans ((congrArg (fun (h : M) => (op c911 h)) s4_8) : (op c911 (op c900 (op c910 c911))) = (op c911 (op c901 (op c910 c911))))).trans ((s4_21 c911 c901 c910) : (op c911 (op c901 (op c910 c911))) = (i1 c901 c911)))
    have s4_33 : c900 = c901 := (((((s4_6 c900 c911).symm : c900 = (op (i1 c900 c911) (op c911 (i1 c900 c911)))).trans ((congrArg (fun (h : M) => (op h (op c911 (i1 c900 c911)))) s4_30) : (op (i1 c900 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c900 c911))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c911) (op c911 h))) s4_30) : (op (i1 c901 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c901 c911))))).trans ((s4_6 c901 c911) : (op (i1 c901 c911) (op c911 (i1 c901 c911))) = c901))
    exact (s4_33 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i2 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op x0 (op x1 x2)) x1 x2) x0 (e4 x1 x2 (op x0 (op x1 x2)))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 (op c900 c910)) = (op c910 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s6_10 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (i2 x0 x1 x2) (op x1 x2)) = x0)
    have s6_11 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op x0 (op x1 x2)) x1 x2) = x0)
    have s6_14 : ∀ (x0 x1 x2 x3 : M), (op (i2 x0 (i2 x1 x2 x3) (op x2 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (i2 x0 (i2 x1 x2 x3) (op x2 x3)) h)) (s6_10 x1 x2 x3).symm) : (op (i2 x0 (i2 x1 x2 x3) (op x2 x3)) x1) = (op (i2 x0 (i2 x1 x2 x3) (op x2 x3)) (op (i2 x1 x2 x3) (op x2 x3)))).trans ((s6_10 x0 (i2 x1 x2 x3) (op x2 x3)) : (op (i2 x0 (i2 x1 x2 x3) (op x2 x3)) (op (i2 x1 x2 x3) (op x2 x3))) = x0))
    have s6_18 : ∀ (x0 x1 : M), (i2 x0 x1 (i1 x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1 (i1 x0 x1))) (s6_8 x0 x1).symm) : (i2 x0 x1 (i1 x0 x1)) = (i2 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1))).trans ((s6_11 (i1 x0 x1) x1 (i1 x0 x1)) : (i2 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1)) = (i1 x0 x1)))
    have s6_27 : ∀ (x0 x1 x2 x3 x4 : M), (i2 x0 (i2 (op x1 x2) x3 x4) (op x3 x4)) = (i2 x0 x1 x2) := fun x0 x1 x2 x3 x4 => (((s6_11 (i2 x0 (i2 (op x1 x2) x3 x4) (op x3 x4)) x1 x2).symm : (i2 x0 (i2 (op x1 x2) x3 x4) (op x3 x4)) = (i2 (op (i2 x0 (i2 (op x1 x2) x3 x4) (op x3 x4)) (op x1 x2)) x1 x2)).trans ((congrArg (fun (h : M) => (i2 h x1 x2)) (s6_14 x0 (op x1 x2) x3 x4)) : (i2 (op (i2 x0 (i2 (op x1 x2) x3 x4) (op x3 x4)) (op x1 x2)) x1 x2) = (i2 x0 x1 x2)))
    have s6_87 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s6_10 x2 x1 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (i2 x2 x1 x0) (op x1 x0)) x0)))).trans ((s6_7 x0 x1 (i2 x2 x1 x0) x0) : (op x0 (op (op x1 (op x0 x1)) (op (op (i2 x2 x1 x0) (op x1 x0)) x0))) = x1))
    have s6_123 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s6_8 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s6_87 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s6_157 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (s6_14 x2 x0 x0 x0).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op (i2 x2 (i2 x0 x0 x0) (op x0 x0)) x0)))).trans ((s6_123 x0 x1 (i2 x2 (i2 x0 x0 x0) (op x0 x0))) : (op x0 (op x1 (op (i2 x2 (i2 x0 x0 x0) (op x0 x0)) x0))) = (i1 x1 x0)))
    have s6_175 : ∀ (x0 x1 x2 : M), (i1 x0 (i2 x1 x0 x2)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 x0 h)) (s6_27 x1 x0 x2 x0 x0).symm) : (i1 x0 (i2 x1 x0 x2)) = (i1 x0 (i2 x1 (i2 (op x0 x2) x0 x0) (op x0 x0)))).trans ((s6_157 (i2 x1 (i2 (op x0 x2) x0 x0) (op x0 x0)) x0 x2).symm : (i1 x0 (i2 x1 (i2 (op x0 x2) x0 x0) (op x0 x0))) = (op (i2 x1 (i2 (op x0 x2) x0 x0) (op x0 x0)) (op x0 x2)))).trans ((s6_14 x1 (op x0 x2) x0 x0) : (op (i2 x1 (i2 (op x0 x2) x0 x0) (op x0 x0)) (op x0 x2)) = x1))
    have s6_196 : ∀ (x0 x1 : M), (i1 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (s6_18 x1 x0).symm) : (i1 x0 (i1 x1 x0)) = (i1 x0 (i2 x1 x0 (i1 x1 x0)))).trans ((s6_175 x0 x1 (i1 x1 x0)) : (i1 x0 (i2 x1 x0 (i1 x1 x0))) = x1))
    have s6_211 : ∀ (x0 x1 x2 : M), (i1 (i2 x0 x1 x2) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (i2 x0 x1 x2) h)) (s6_175 x1 x0 x2).symm) : (i1 (i2 x0 x1 x2) x0) = (i1 (i2 x0 x1 x2) (i1 x1 (i2 x0 x1 x2)))).trans ((s6_196 (i2 x0 x1 x2) x1) : (i1 (i2 x0 x1 x2) (i1 x1 (i2 x0 x1 x2))) = x1))
    have s6_212 : ∀ (x0 x1 : M), (i1 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i1 x0 x1) h)) (s6_196 x1 x0).symm) : (i1 (i1 x0 x1) x0) = (i1 (i1 x0 x1) (i1 x1 (i1 x0 x1)))).trans ((s6_196 (i1 x0 x1) x1) : (i1 (i1 x0 x1) (i1 x1 (i1 x0 x1))) = x1))
    have s6_220 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (i1 x0 x1) := fun x0 x1 x2 => (((s6_212 x1 (i2 x0 x1 x2)).symm : (i2 x0 x1 x2) = (i1 (i1 x1 (i2 x0 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (s6_175 x1 x0 x2)) : (i1 (i1 x1 (i2 x0 x1 x2)) x1) = (i1 x0 x1)))
    have s6_246 : ∀ (x0 x1 x2 x3 : M), (i2 (op x0 x1) x2 x3) = x0 := fun x0 x1 x2 x3 => ((((s6_211 x0 (i2 (op x0 x1) x2 x3) (op x2 x3)).symm : (i2 (op x0 x1) x2 x3) = (i1 (i2 x0 (i2 (op x0 x1) x2 x3) (op x2 x3)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (s6_27 x0 x0 x1 x2 x3)) : (i1 (i2 x0 (i2 (op x0 x1) x2 x3) (op x2 x3)) x0) = (i1 (i2 x0 x0 x1) x0))).trans ((s6_211 x0 x0 x1) : (i1 (i2 x0 x0 x1) x0) = x0))
    have s6_251 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((s6_220 (op x0 x1) x2 x0).symm : (i1 (op x0 x1) x2) = (i2 (op x0 x1) x2 x0)).trans ((s6_246 x0 x1 x2 x0) : (i2 (op x0 x1) x2 x0) = x0))
    have s6_253 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s6_196 (op x1 x0) x0).symm : x0 = (i1 (op x1 x0) (i1 x0 (op x1 x0)))).trans ((s6_251 x1 x0 (i1 x0 (op x1 x0))) : (i1 (op x1 x0) (i1 x0 (op x1 x0))) = x1))
    exact (((s6_253 c900 c900).symm : c900 = c900).trans ((s6_253 c900 c901) : c900 = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (op (i3 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x0 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x0 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x0))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e11 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (i2 x0 x1 x2) (op x1 x2)) = x0)
  have e13 : ∀ (x0 x1 : M), (op x0 (op (i3 x1 x0) x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (op (i3 x1 x0) x0)) = x1)
  have e184 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (e11 x2 x1 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (i2 x2 x1 x0) (op x1 x0)) x0)))).trans ((e8 x0 x1 (i2 x2 x1 x0) x0) : (op x0 (op (op x1 (op x0 x1)) (op (op (i2 x2 x1 x0) (op x1 x0)) x0))) = x1))
  have e220 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e9 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((e184 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
  have e268 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e13 x0 x1).symm) : (op x0 x1) = (op x0 (op x0 (op (i3 x1 x0) x0)))).trans ((e220 x0 x0 (i3 x1 x0)) : (op x0 (op x0 (op (i3 x1 x0) x0))) = (i1 x0 x0)))
  have e295 : ∀ (x0 x1 : M), (i1 x0 x0) = x1 := fun x0 x1 => (((e268 x0 (op (i3 x1 x0) x0)).symm : (i1 x0 x0) = (op x0 (op (i3 x1 x0) x0))).trans ((e13 x0 x1) : (op x0 (op (i3 x1 x0) x0)) = x1))
  intro ua ub
  exact (e295 ua ua).symm.trans (e295 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op x0 x3)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

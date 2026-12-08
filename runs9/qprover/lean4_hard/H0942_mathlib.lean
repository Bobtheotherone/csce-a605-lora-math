import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 (op x1 x1)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 (op x1 x1)) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 (op x0 x0)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x2 (op x0 x0)) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c900 (op c910 c910)) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 (op c910 c910)) c910)))) s2_4) : (op c910 (op (op c900 c910) (op (op c900 (op c910 c910)) c910))) = (op c910 (op (op c901 c910) (op (op c900 (op c910 c910)) c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op c900 (op c910 c910)) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 (op x0 x0)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x2 (op x0 x0)) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s4_6 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 (op x0 x0)) (op x0 x0)) x0)))).trans ((s4_5 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (op (i1 x2 (op x0 x0)) (op x0 x0)) x0))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s4_11 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_16 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_16 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_25 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_25 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c910 (op c900 c900)) = (op c910 (op c901 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 (op x0 x0)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x2 (op x0 x0)) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_20 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s6_8 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 (op x0 x0)) (op x0 x0)) x0)))).trans ((s6_7 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (op (i1 x2 (op x0 x0)) (op x0 x0)) x0))) = x1))
    have s6_28 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s6_20 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s6_39 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_28 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_39 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_39 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (op (i3 x2 x1) (i3 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x0 x0))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x0 x0))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 (op x0 x0)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 (op x0 x0)) x1) x0 (e6 x1 (op x1 (op x0 x0)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 (op x0 x0)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x2 (op x0 x0)) x0))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 (op x1 x1)) x0) = x1)
  have e112 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op (op x2 (op x0 x0)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op (op x2 (op x0 x0)) x0)), (e8 x0 h x2)⟩) (op (op (op x0 x3) x0) (op (op x2 (op x0 x0)) x0)) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e113⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op x0 (op x1 x1)) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 (op x1 x1)) x1)), fun x0 x1 => rfl⟩
  have e114 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x0 (op x1 x1)) x1)) = (d1 x0 x1) := fun x0 x1 => ((e113 x0 x1).symm : (op (op x0 x1) (op (op x0 (op x1 x1)) x1)) = (d1 x0 x1))
  have e116 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e113 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) x0) (op (op (op x0 x1) (op x0 x0)) x0))).trans ((e112 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (op (op (op x0 x1) (op x0 x0)) x0)) = x1))
  have e117 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op (op x2 (op x0 x0)) x0)) = x1 := fun x0 x1 x2 => ((e112 x0 x2 x1) : (op (op (op x0 x1) x0) (op (op x2 (op x0 x0)) x0)) = x1)
  have e118 : ∀ (x0 x2 x3 : M), (op (op x0 (op x3 (op (op x2 (op x0 x0)) x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x2 (op x0 x0)) x0)))) (fun (h : M) => ⟨(op h x0), (e8 x0 h x2)⟩) (op (op x0 (op x3 (op (op x2 (op x0 x0)) x0))) x0) x3 (e8 x0 (op x0 (op x3 (op (op x2 (op x0 x0)) x0))) x2)
  have e119 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op (op x2 (op x0 x0)) x0))) x0) = x1 := fun x0 x1 x2 => ((e118 x0 x2 x1) : (op (op x0 (op x1 (op (op x2 (op x0 x0)) x0))) x0) = x1)
  have e156 : ∀ (x0 x1 : M), (d1 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e9 x0 x1).symm) : (d1 x0 (i1 x0 x1)) = (d1 (op (i1 x0 x1) x1) (i1 x0 x1))).trans ((e116 (i1 x0 x1) x1) : (d1 (op (i1 x0 x1) x1) (i1 x0 x1)) = x1))
  have e195 : ∀ (x0 : M), (op (op x0 (op x0 x0)) x0) = x0 := fun x0 => ((((e14 x0 (op (op x0 (op x0 x0)) x0)).symm : (op (op x0 (op x0 x0)) x0) = (i3 (op x0 (op (op (op x0 (op x0 x0)) x0) (op (op x0 (op x0 x0)) x0))) x0)).trans ((congrArg (fun (h : M) => (i3 (op x0 h) x0)) (e117 x0 (op x0 x0) x0)) : (i3 (op x0 (op (op (op x0 (op x0 x0)) x0) (op (op x0 (op x0 x0)) x0))) x0) = (i3 (op x0 (op x0 x0)) x0))).trans ((e14 x0 x0) : (i3 (op x0 (op x0 x0)) x0) = x0))
  have e233 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e195 x0).symm) : (op x0 (op (op x1 x0) x0)) = (op x0 (op (op x1 x0) (op (op x0 (op x0 x0)) x0)))).trans ((e8 x0 x1 x0) : (op x0 (op (op x1 x0) (op (op x0 (op x0 x0)) x0))) = x1))
  have e237 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e195 x0).symm) : (op (op x0 x0) x0) = (op (op x0 x0) (op (op x0 (op x0 x0)) x0))).trans ((e114 x0 x0) : (op (op x0 x0) (op (op x0 (op x0 x0)) x0)) = (d1 x0 x0)))
  have e241 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e195 x0).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 x1) x0) (op (op x0 (op x0 x0)) x0))).trans ((e117 x0 x1 x0) : (op (op (op x0 x1) x0) (op (op x0 (op x0 x0)) x0)) = x1))
  have e256 : ∀ (x0 x2 : M), (op (op x0 (op x2 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(op h x0), (e233 x0 h)⟩) (op (op x0 (op x2 x0)) x0) x2 (e233 x0 (op x0 (op x2 x0)))
  have e257 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x0) = x1 := fun x0 x1 => ((e256 x0 x1) : (op (op x0 (op x1 x0)) x0) = x1)
  have e283 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e9 x1 x0).symm) : (op (op x0 x1) x0) = (op (op x0 (op (i1 x1 x0) x0)) x0)).trans ((e257 x0 (i1 x1 x0)) : (op (op x0 (op (i1 x1 x0) x0)) x0) = (i1 x1 x0)))
  have e352 : ∀ (x0 : M), (op (d1 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e237 x0).symm) : (op (d1 x0 x0) x0) = (op (op (op x0 x0) x0) x0)).trans ((e241 x0 x0) : (op (op (op x0 x0) x0) x0) = x0))
  have e355 : ∀ (x0 : M), (i1 x0 x0) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e352 x0).symm) : (i1 x0 x0) = (i1 (op (d1 x0 x0) x0) x0)).trans ((e10 (d1 x0 x0) x0) : (i1 (op (d1 x0 x0) x0) x0) = (d1 x0 x0)))
  have e516 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x1 (op x2 x2)) x2)) x2) = x0 := fun x0 x1 x2 => (((e283 x2 (op x0 (op (op x1 (op x2 x2)) x2))).symm : (i1 (op x0 (op (op x1 (op x2 x2)) x2)) x2) = (op (op x2 (op x0 (op (op x1 (op x2 x2)) x2))) x2)).trans ((e119 x2 x0 x1) : (op (op x2 (op x0 (op (op x1 (op x2 x2)) x2))) x2) = x0))
  obtain ⟨d2, e518⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 (op x1 x1)) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 (op x1 x1)) x1)), fun x0 x1 => rfl⟩
  have e520 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e518 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op x0 (op (op x0 (op x1 x1)) x1)) x1)).trans ((e516 x0 x0 x1) : (i1 (op x0 (op (op x0 (op x1 x1)) x1)) x1) = x0))
  have e524 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x2)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op x0 (op h x2)) x2)) (e9 x1 (op x2 x2)).symm) : (i1 (op x0 (op x1 x2)) x2) = (i1 (op x0 (op (op (i1 x1 (op x2 x2)) (op x2 x2)) x2)) x2)).trans ((e516 x0 (i1 x1 (op x2 x2)) x2) : (i1 (op x0 (op (op (i1 x1 (op x2 x2)) (op x2 x2)) x2)) x2) = x0))
  have e549 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e520 x0 x1).symm) : (op x0 x1) = (op (i1 (d2 x0 x1) x1) x1)).trans ((e9 (d2 x0 x1) x1) : (op (i1 (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e558 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d2 x0 x1) h)) (e520 x0 x1).symm) : (d1 (d2 x0 x1) x0) = (d1 (d2 x0 x1) (i1 (d2 x0 x1) x1))).trans ((e156 (d2 x0 x1) x1) : (d1 (d2 x0 x1) (i1 (d2 x0 x1) x1)) = x1))
  have e669 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 (d2 x1 x2)) x2) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 h x2)) (e549 x0 (d2 x1 x2)).symm) : (i1 (d2 x0 (d2 x1 x2)) x2) = (i1 (op x0 (d2 x1 x2)) x2)).trans ((congrArg (fun (h : M) => (i1 (op x0 h) x2)) (e549 x1 x2).symm) : (i1 (op x0 (d2 x1 x2)) x2) = (i1 (op x0 (op x1 x2)) x2))).trans ((e524 x0 x1 x2) : (i1 (op x0 (op x1 x2)) x2) = x0))
  have e673 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => ((((e558 x0 (d2 x0 x1)).symm : (d2 x0 x1) = (d1 (d2 x0 (d2 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d1 (d2 x0 (d2 x0 x1)) h)) (e669 x0 x0 x1).symm) : (d1 (d2 x0 (d2 x0 x1)) x0) = (d1 (d2 x0 (d2 x0 x1)) (i1 (d2 x0 (d2 x0 x1)) x1)))).trans ((e156 (d2 x0 (d2 x0 x1)) x1) : (d1 (d2 x0 (d2 x0 x1)) (i1 (d2 x0 (d2 x0 x1)) x1)) = x1))
  have e689 : ∀ (x0 x1 : M), (d1 x0 x0) = x1 := fun x0 x1 => ((((e355 x0).symm : (d1 x0 x0) = (i1 x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e673 x1 x0).symm) : (i1 x0 x0) = (i1 (d2 x1 x0) x0))).trans ((e520 x1 x0) : (i1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e689 ua ua).symm.trans (e689 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 (op x1 x1)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

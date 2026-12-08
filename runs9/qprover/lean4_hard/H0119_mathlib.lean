import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) (op (op x0 x1) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) (op (op x0 x1) x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) x0) x0) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 (op c900 c910)) (op (op c900 c910) c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 (op c900 c910)) h) c910) c910)) s2_4) : (op (op (op (op c910 (op c900 c910)) (op (op c900 c910) c900)) c910) c910) = (op (op (op (op c910 (op c900 c910)) (op (op c901 c910) c901)) c910) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 (op c900 c910)) (op (op c901 c910) c901)) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c911 c910)) (op (op c900 c910) c900)) = (op (op c910 (op c911 c910)) (op (op c901 c910) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) x0) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
    have s4_8 : (op (op c910 (op c911 c910)) (op (op c900 c910) c900)) = (op (op c910 (op c911 c910)) (op (op c901 c910) c901)) := (hyp : (op (op c910 (op c911 c910)) (op (op c900 c910) c900)) = (op (op c910 (op c911 c910)) (op (op c901 c910) c901)))
    have s4_14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op (op x2 x0) x2)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op (op x2 x0) x2)) x0) x0)) (s4_5 x0 x0 x1).symm) : (op (op (op (op x0 x1) (op (op x2 x0) x2)) x0) x0) = (op (op (op (op x0 (op (op (op (op x0 (op x0 x0)) (op (op x1 x0) x1)) x0) x0)) (op (op x2 x0) x2)) x0) x0)).trans ((s4_5 x0 (op (op (op x0 (op x0 x0)) (op (op x1 x0) x1)) x0) x2) : (op (op (op (op x0 (op (op (op (op x0 (op x0 x0)) (op (op x1 x0) x1)) x0) x0)) (op (op x2 x0) x2)) x0) x0) = x2))
    have s4_21 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x0) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) h) x0) x0)) (s4_6 x2 x0).symm) : (op (op (op (op x0 x1) x2) x0) x0) = (op (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0) x0)).trans ((s4_14 x0 x1 (i1 x2 x0)) : (op (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0) x0) = (i1 x2 x0)))
    have s4_43 : c900 = c901 := ((((((s4_7 c900 c910).symm : c900 = (i1 (op (op c900 c910) c900) c910)).trans ((s4_21 c910 (op c911 c910) (op (op c900 c910) c900)).symm : (i1 (op (op c900 c910) c900) c910) = (op (op (op (op c910 (op c911 c910)) (op (op c900 c910) c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s4_8) : (op (op (op (op c910 (op c911 c910)) (op (op c900 c910) c900)) c910) c910) = (op (op (op (op c910 (op c911 c910)) (op (op c901 c910) c901)) c910) c910))).trans ((s4_21 c910 (op c911 c910) (op (op c901 c910) c901)) : (op (op (op (op c910 (op c911 c910)) (op (op c901 c910) c901)) c910) c910) = (i1 (op (op c901 c910) c901) c910))).trans ((s4_7 c901 c910) : (i1 (op (op c901 c910) c901) c910) = c901))
    exact (s4_43 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x2 x1)) (op (op (i2 x3 x1 x2) x1) (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x2 x1)) (op (op x0 x1) x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x2 x1)) (op (op x0 x1) x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x1 (op x2 x1)) (op (op x0 x1) x0)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x1 (op x2 x1)) (op (op x0 x1) x0)) x1 x2) x0 (e4 x1 x2 (op (op x1 (op x2 x1)) (op (op x0 x1) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) x0) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) x0 x1) = x2)
  have e13 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x0)) (op (op (i2 x3 x0 x1) x0) (i2 x3 x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 h x0 x1)) (fun (h : M) => ⟨(op (op x0 (op x1 x0)) (op (op h x0) h)), (e10 x0 x1 h)⟩) (op (op x0 (op x1 x0)) (op (op (i2 x3 x0 x1) x0) (i2 x3 x0 x1))) x3 (e10 x0 x1 (i2 x3 x0 x1))
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x2 x1)) (op (op x0 x1) x0)) := ⟨fun x0 x1 x2 => (op (op x1 (op x2 x1)) (op (op x0 x1) x0)), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e14 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op x2 x0) x2)) = (d1 x2 x0 x1))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e14 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op x1 (op x2 x1)) (op (op (i2 x0 x1 x2) x1) (i2 x0 x1 x2)))).trans ((e13 x1 x2 x0) : (op (op x1 (op x2 x1)) (op (op (i2 x0 x1 x2) x1) (i2 x0 x1 x2))) = x0))
  have e27 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) x2) = (d1 (i1 x2 x0) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e7 x2 x0).symm) : (op (op x0 (op x1 x0)) x2) = (op (op x0 (op x1 x0)) (op (op (i1 x2 x0) x0) (i1 x2 x0)))).trans ((e15 x0 x1 (i1 x2 x0)) : (op (op x0 (op x1 x0)) (op (op (i1 x2 x0) x0) (i1 x2 x0))) = (d1 (i1 x2 x0) x0 x1)))
  have e35 : ∀ (x0 x1 : M), (i1 (d1 (i1 x0 x0) x0 x1) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x1 x0))) (e27 x0 x1 x0).symm) : (i1 (d1 (i1 x0 x0) x0 x1) (op x1 x0)) = (i1 (op (op x0 (op x1 x0)) x0) (op x1 x0))).trans ((e8 x0 (op x1 x0)) : (i1 (op (op x0 (op x1 x0)) x0) (op x1 x0)) = x0))
  have e42 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d1 h x1 x2) x1) x1)) (e8 x0 x1).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (d1 (i1 (op (op x0 x1) x0) x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e27 x1 x2 (op (op x0 x1) x0)).symm) : (op (op (d1 (i1 (op (op x0 x1) x0) x1) x1 x2) x1) x1) = (op (op (op (op x1 (op x2 x1)) (op (op x0 x1) x0)) x1) x1))).trans ((e6 x1 x2 x0) : (op (op (op (op x1 (op x2 x1)) (op (op x0 x1) x0)) x1) x1) = x0))
  have e43 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e42 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e42 (op x3 x1) x1 x2)
  obtain ⟨d2, e44⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e44 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e42 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e47 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e44 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e43 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e48 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e43 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e49 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e42 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e42 (op (op x3 x1) x1) x1 x2)
  have e50 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e49 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e52 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e42 (i2 x0 x1 x2) x1 x2).symm : (i2 x0 x1 x2) = (op (op (d1 (i2 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e17 x0 x1 x2)) : (op (op (d1 (i2 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e58 : ∀ (x0 x1 : M), (i1 (d1 (i1 x0 x0) x0 (d2 x1 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d1 (i1 x0 x0) x0 (d2 x1 x0)) h)) (e46 x1 x0).symm) : (i1 (d1 (i1 x0 x0) x0 (d2 x1 x0)) x1) = (i1 (d1 (i1 x0 x0) x0 (d2 x1 x0)) (op (d2 x1 x0) x0))).trans ((e35 x0 (d2 x1 x0)) : (i1 (d1 (i1 x0 x0) x0 (d2 x1 x0)) (op (d2 x1 x0) x0)) = x0))
  have e60 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = (d2 x0 (i1 x0 x1)) := fun x0 x1 => (((e47 (op (i1 x0 x1) x1) (i1 x0 x1)).symm : (op (i1 x0 x1) x1) = (d2 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1))).trans ((congrArg (fun (h : M) => (d2 h (i1 x0 x1))) (e7 x0 x1)) : (d2 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1)) = (d2 x0 (i1 x0 x1))))
  have e62 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e47 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e42 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) x1) x1) = (d2 x0 x1)))
  have e74 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e47 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d2 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e48 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d2 x0 x1)))
  have e80 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e42 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e50 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e84 : ∀ (x0 x1 x2 x3 : M), (d1 (i2 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e80 (i2 x0 x1 x2) x1 x2 x3).symm : (d1 (i2 x0 x1 x2) x1 x3) = (d1 (i2 x0 x1 x2) x1 x2)).trans ((e17 x0 x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = x0))
  have e94 : ∀ (x0 x1 : M), (i1 (i2 x0 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (e52 x0 x0 x1)) : (i1 (i2 x0 x0 x1) x0) = (i1 (op (op x0 x0) x0) x0)).trans ((e8 x0 x0) : (i1 (op (op x0 x0) x0) x0) = x0))
  have e109 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((e47 (d1 x0 x1 x2) x1).symm : (d1 x0 x1 x2) = (d2 (op (d1 x0 x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e62 x0 x1 x2)) : (d2 (op (d1 x0 x1 x2) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e136 : ∀ (x0 x1 : M), (i1 (d2 (d2 (i1 x0 x0) x0) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e109 (i1 x0 x0) x0 (d2 x1 x0)).symm) : (i1 (d2 (d2 (i1 x0 x0) x0) x0) x1) = (i1 (d1 (i1 x0 x0) x0 (d2 x1 x0)) x1)).trans ((e58 x0 x1) : (i1 (d1 (i1 x0 x0) x0 (d2 x1 x0)) x1) = x0))
  have e137 : ∀ (x1 x2 : M), (d2 (d2 (i1 (i1 x2 x1) (i1 x2 x1)) (i1 x2 x1)) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(d2 (d2 (i1 h h) h) h), (e136 h x1)⟩) (d2 (d2 (i1 (i1 x2 x1) (i1 x2 x1)) (i1 x2 x1)) (i1 x2 x1)) x2 (e136 (i1 x2 x1) x1)
  obtain ⟨d3, e138⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d2 (i1 x0 x0) x0) x0) := ⟨fun x0 => (d2 (d2 (i1 x0 x0) x0) x0), fun x0 => rfl⟩
  have e139 : ∀ (x0 : M), (d2 (d2 (i1 x0 x0) x0) x0) = (d3 x0) := fun x0 => ((e138 x0).symm : (d2 (d2 (i1 x0 x0) x0) x0) = (d3 x0))
  have e140 : ∀ (x0 x1 : M), (i1 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e138 x0)) : (i1 (d3 x0) x1) = (i1 (d2 (d2 (i1 x0 x0) x0) x0) x1)).trans ((e136 x0 x1) : (i1 (d2 (d2 (i1 x0 x0) x0) x0) x1) = x0))
  have e141 : ∀ (x0 x1 : M), (d3 (i1 x0 x1)) = x0 := fun x0 x1 => (((e138 (i1 x0 x1)) : (d3 (i1 x0 x1)) = (d2 (d2 (i1 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) (i1 x0 x1))).trans ((e137 x1 x0) : (d2 (d2 (i1 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) (i1 x0 x1)) = x0))
  have e150 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d3 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e140 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (i1 (d3 x0) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (i1 (d3 x0) x1))) (e140 x0 x1).symm) : (op (op x0 x1) (i1 (d3 x0) x1)) = (op (op (i1 (d3 x0) x1) x1) (i1 (d3 x0) x1)))).trans ((e7 (d3 x0) x1) : (op (op (i1 (d3 x0) x1) x1) (i1 (d3 x0) x1)) = (d3 x0)))
  have e152 : ∀ (x0 x1 : M), (op x0 x1) = (d2 (d3 x0) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e140 x0 x1).symm) : (op x0 x1) = (op (i1 (d3 x0) x1) x1)).trans ((e60 (d3 x0) x1) : (op (i1 (d3 x0) x1) x1) = (d2 (d3 x0) (i1 (d3 x0) x1)))).trans ((congrArg (fun (h : M) => (d2 (d3 x0) h)) (e140 x0 x1)) : (d2 (d3 x0) (i1 (d3 x0) x1)) = (d2 (d3 x0) x0)))
  have e157 : ∀ (x0 x1 : M), (i2 x0 x0 x1) = (d3 x0) := fun x0 x1 => (((e141 (i2 x0 x0 x1) x0).symm : (i2 x0 x0 x1) = (d3 (i1 (i2 x0 x0 x1) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e94 x0 x1)) : (d3 (i1 (i2 x0 x0 x1) x0)) = (d3 x0)))
  have e159 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1)) (e141 x0 x2).symm) : (i1 x0 x1) = (i1 (d3 (i1 x0 x2)) x1)).trans ((e140 (i1 x0 x2) x1) : (i1 (d3 (i1 x0 x2)) x1) = (i1 x0 x2)))
  have e165 : ∀ (x0 x1 : M), (d1 (d3 x0) x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0 x1)) (e157 x0 x0).symm) : (d1 (d3 x0) x0 x1) = (d1 (i2 x0 x0 x0) x0 x1)).trans ((e84 x0 x0 x0 x1) : (d1 (i2 x0 x0 x0) x0 x1) = x0))
  have e184 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x0 := fun x0 x1 => ((((e74 (op x0 x1) x0 x0).symm : (d2 (op x0 x1) x0) = (d1 (op (op x0 x1) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e150 x0 x1)) : (d1 (op (op x0 x1) x0) x0 x0) = (d1 (d3 x0) x0 x0))).trans ((e165 x0 x0) : (d1 (d3 x0) x0 x0) = x0))
  have e188 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e184 x0 x1).symm) : (op x0 x0) = (op (d2 (op x0 x1) x0) x0)).trans ((e46 (op x0 x1) x0) : (op (d2 (op x0 x1) x0) x0) = (op x0 x1)))
  have e201 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e188 x0 x1)) : (d2 (op x0 x0) x1) = (d2 (op x0 x1) x1)).trans ((e47 x0 x1) : (d2 (op x0 x1) x1) = x0))
  have e205 : ∀ (x1 x2 : M), (op (d2 x2 x1) (d2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op h h), (e201 h x1)⟩) (op (d2 x2 x1) (d2 x2 x1)) x2 (e201 (d2 x2 x1) x1)
  have e206 : ∀ (x0 x1 : M), (op (d2 x0 x1) (d2 x0 x1)) = x0 := fun x0 x1 => ((e205 x1 x0) : (op (d2 x0 x1) (d2 x0 x1)) = x0)
  have e210 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e188 x0 x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 x0) x2)).trans ((e201 x0 x2) : (d2 (op x0 x0) x2) = x0))
  have e213 : ∀ (x0 x1 : M), (op x0 x0) = (d3 (d2 x0 x1)) := fun x0 x1 => (((((e188 x0 (d2 x0 x1)) : (op x0 x0) = (op x0 (d2 x0 x1))).trans ((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e206 x0 x1).symm) : (op x0 (d2 x0 x1)) = (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)))).trans ((e52 (d2 x0 x1) (d2 x0 x1) x0).symm : (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) = (i2 (d2 x0 x1) (d2 x0 x1) x0))).trans ((e157 (d2 x0 x1) x0) : (i2 (d2 x0 x1) (d2 x0 x1) x0) = (d3 (d2 x0 x1))))
  have e224 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e188 (d2 x0 x1) x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) (d2 x0 x1))).trans ((e206 x0 x1) : (op (d2 x0 x1) (d2 x0 x1)) = x0))
  have e237 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 (d3 x0) x2) := fun x0 x1 x2 => (((e210 (op x0 x1) x0 x2).symm : (op x0 x1) = (d2 (op (op x0 x1) x0) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e150 x0 x1)) : (d2 (op (op x0 x1) x0) x2) = (d2 (d3 x0) x2)))
  have e262 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x1 x2) = (d3 x1) := fun x0 x1 x2 => ((((e27 x1 x2 x0).symm : (d1 (i1 x0 x1) x1 x2) = (op (op x1 (op x2 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e152 x1 (op x2 x1))) : (op (op x1 (op x2 x1)) x0) = (op (d2 (d3 x1) x1) x0))).trans ((e224 (d3 x1) x1 x0) : (op (d2 (d3 x1) x1) x0) = (d3 x1)))
  have e284 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 (d2 x0 x2)) := fun x0 x1 x2 => (((e188 x0 x1).symm : (op x0 x1) = (op x0 x0)).trans ((e213 x0 x2) : (op x0 x0) = (d3 (d2 x0 x2))))
  have e294 : ∀ (x0 x1 x2 : M), (d1 (d3 x0) x1 x2) = x0 := fun x0 x1 x2 => ((((e109 (d3 x0) x1 x2) : (d1 (d3 x0) x1 x2) = (d2 (d2 (d3 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e237 x0 x0 x1).symm) : (d2 (d2 (d3 x0) x1) x1) = (d2 (op x0 x0) x1))).trans ((e210 x0 x0 x1) : (d2 (op x0 x0) x1) = x0))
  have e334 : ∀ (x0 : M), (i1 x0 x0) = (d3 (d3 x0)) := fun x0 => ((((e224 (i1 x0 x0) x0 x0).symm : (i1 x0 x0) = (op (d2 (i1 x0 x0) x0) x0)).trans ((e284 (d2 (i1 x0 x0) x0) x0 x0) : (op (d2 (i1 x0 x0) x0) x0) = (d3 (d2 (d2 (i1 x0 x0) x0) x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e139 x0)) : (d3 (d2 (d2 (i1 x0 x0) x0) x0)) = (d3 (d3 x0))))
  have e340 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = x0 := fun x0 => (((e334 (d3 x0)).symm : (d3 (d3 (d3 x0))) = (i1 (d3 x0) (d3 x0))).trans ((e140 x0 (d3 x0)) : (i1 (d3 x0) (d3 x0)) = x0))
  have e341 : ∀ (x0 x1 : M), (i1 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => (((e159 x0 x0 x1).symm : (i1 x0 x1) = (i1 x0 x0)).trans ((e334 x0) : (i1 x0 x0) = (d3 (d3 x0))))
  have e346 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d3 (d3 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e340 x0).symm) : (d1 x0 x1 x2) = (d1 (d3 (d3 (d3 x0))) x1 x2)).trans ((e294 (d3 (d3 x0)) x1 x2) : (d1 (d3 (d3 (d3 x0))) x1 x2) = (d3 (d3 x0))))
  have e367 : ∀ (x0 x1 : M), (d3 x0) = (d3 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (d3 h)) (e340 x0).symm) : (d3 x0) = (d3 (d3 (d3 (d3 x0))))).trans ((e346 (d3 (d3 x0)) x1 x0).symm : (d3 (d3 (d3 (d3 x0)))) = (d1 (d3 (d3 x0)) x1 x0))).trans ((congrArg (fun (h : M) => (d1 h x1 x0)) (e341 x0 x1).symm) : (d1 (d3 (d3 x0)) x1 x0) = (d1 (i1 x0 x1) x1 x0))).trans ((e262 x0 x1 x0) : (d1 (i1 x0 x1) x1 x0) = (d3 x1)))
  have e368 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((e367 (d3 (d3 x1)) x0).symm : (d3 x0) = (d3 (d3 (d3 x1)))).trans ((e340 x1) : (d3 (d3 (d3 x1))) = x1))
  intro ua ub
  exact (e368 ua ua).symm.trans (e368 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x2 x1)) (op (op x0 x1) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

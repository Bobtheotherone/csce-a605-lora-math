import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op x0 x1) (op x1 x0)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op x0 x1) (op x1 x0)) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op x2 x0) (op x0 x2)) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op x2 x0) (op x0 x2)) x0)) = x2)
    have s2_4 : (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)) := (hyp : (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op c900 c910)) (op (op (op c900 c910) (op c910 c900)) c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op c900 c910)) (op h c910))) s2_4) : (op (op c910 (op c900 c910)) (op (op (op c900 c910) (op c910 c900)) c910)) = (op (op c910 (op c900 c910)) (op (op (op c901 c910) (op c910 c901)) c910)))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op c900 c910)) (op (op (op c901 c910) (op c910 c901)) c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) (op x1 x0)) x1) x0 (e2 x1 (op (op x0 x1) (op x1 x0)))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c910) = (op (op c901 c910) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op x2 x0) (op x0 x2)) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op x2 x0) (op x0 x2)) x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1))) = x0)
    have s4_8 : (op (op c900 c910) c910) = (op (op c901 c910) c910) := (hyp : (op (op c900 c910) c910) = (op (op c901 c910) c910))
    have s4_18 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 x0)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) (op h x0))) (s4_6 x2 x0).symm) : (op (op x0 (op x1 x0)) (op x2 x0)) = (op (op x0 (op x1 x0)) (op (op (op (i1 x2 x0) x0) (op x0 (i1 x2 x0))) x0))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op x0 (op x1 x0)) (op (op (op (i1 x2 x0) x0) (op x0 (i1 x2 x0))) x0)) = (i1 x2 x0)))
    have s4_24 : (i1 (op c900 c910) c910) = (i1 (op c901 c910) c910) := ((((s4_18 c910 c900 (op c900 c910)).symm : (i1 (op c900 c910) c910) = (op (op c910 (op c900 c910)) (op (op c900 c910) c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op c900 c910)) h)) s4_8) : (op (op c910 (op c900 c910)) (op (op c900 c910) c910)) = (op (op c910 (op c900 c910)) (op (op c901 c910) c910)))).trans ((s4_18 c910 c900 (op c901 c910)) : (op (op c910 (op c900 c910)) (op (op c901 c910) c910)) = (i1 (op c901 c910) c910)))
    have s4_31 : (op c900 c910) = (op c901 c910) := (((((s4_6 (op c900 c910) c910).symm : (op c900 c910) = (op (op (i1 (op c900 c910) c910) c910) (op c910 (i1 (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op h c910) (op c910 (i1 (op c900 c910) c910)))) s4_24) : (op (op (i1 (op c900 c910) c910) c910) (op c910 (i1 (op c900 c910) c910))) = (op (op (i1 (op c901 c910) c910) c910) (op c910 (i1 (op c900 c910) c910))))).trans ((congrArg (fun (h : M) => (op (op (i1 (op c901 c910) c910) c910) (op c910 h))) s4_24) : (op (op (i1 (op c901 c910) c910) c910) (op c910 (i1 (op c900 c910) c910))) = (op (op (i1 (op c901 c910) c910) c910) (op c910 (i1 (op c901 c910) c910))))).trans ((s4_6 (op c901 c910) c910) : (op (op (i1 (op c901 c910) c910) c910) (op c910 (i1 (op c901 c910) c910))) = (op c901 c910)))
    have s4_35 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_18 c910 c900 c900).symm : (i1 c900 c910) = (op (op c910 (op c900 c910)) (op c900 c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op c900 c910)) h)) s4_31) : (op (op c910 (op c900 c910)) (op c900 c910)) = (op (op c910 (op c900 c910)) (op c901 c910)))).trans ((s4_18 c910 c900 c901) : (op (op c910 (op c900 c910)) (op c901 c910)) = (i1 c901 c910)))
    have s4_36 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (op (i1 c900 c910) c910) (op c910 (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op h c910) (op c910 (i1 c900 c910)))) s4_35) : (op (op (i1 c900 c910) c910) (op c910 (i1 c900 c910))) = (op (op (i1 c901 c910) c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) c910) (op c910 h))) s4_35) : (op (op (i1 c901 c910) c910) (op c910 (i1 c900 c910))) = (op (op (i1 c901 c910) c910) (op c910 (i1 c901 c910))))).trans ((s4_6 c901 c910) : (op (op (i1 c901 c910) c910) (op c910 (i1 c901 c910))) = c901))
    exact (s4_36 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x1) x1) x0 (e4 x1 (op (op x0 x1) x1))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op (op x2 x0) (op x0 x2)) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op (op x2 x0) (op x0 x2)) x0)) = x2)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x1) x1) = x0)
  have e11 : ∀ (x1 x2 : M), (op (i2 (op x2 x1) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (i2 h x1) x1), (e9 h x1)⟩) (op (i2 (op x2 x1) x1) x1) x2 (e9 (op x2 x1) x1)
  have e12 : ∀ (x0 x1 : M), (op (i2 (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((e11 x1 x0) : (op (i2 (op x0 x1) x1) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = (i2 (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i2 h x1) x1)) (e12 x0 x1).symm) : (op (i2 x0 x1) x1) = (op (i2 (op (i2 (op x0 x1) x1) x1) x1) x1)).trans ((e12 (i2 (op x0 x1) x1) x1) : (op (i2 (op (i2 (op x0 x1) x1) x1) x1) x1) = (i2 (op x0 x1) x1)))
  have e16 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 h)), (e8 h x1)⟩) (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) x2 (e8 (i1 x2 x1) x1)
  obtain ⟨d1, e17⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e17 x0 x1).symm : (op (op x0 x1) (op x1 x0)) = (d1 x0 x1))
  have e20 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e17 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1)))).trans ((e16 x1 x0) : (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1))) = x0))
  have e32 : ∀ (x0 x1 : M), (i2 (op (d1 x0 x1) (op x1 x0)) (op x1 x0)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h (op x1 x0)) (op x1 x0))) (e18 x0 x1).symm) : (i2 (op (d1 x0 x1) (op x1 x0)) (op x1 x0)) = (i2 (op (op (op x0 x1) (op x1 x0)) (op x1 x0)) (op x1 x0))).trans ((e10 (op x0 x1) (op x1 x0)) : (i2 (op (op (op x0 x1) (op x1 x0)) (op x1 x0)) (op x1 x0)) = (op x0 x1)))
  have e42 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (d1 x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) (op h x0))) (e18 x2 x0).symm) : (op (op x0 (op x1 x0)) (op (d1 x2 x0) x0)) = (op (op x0 (op x1 x0)) (op (op (op x2 x0) (op x0 x2)) x0))).trans ((e6 x0 x1 x2) : (op (op x0 (op x1 x0)) (op (op (op x2 x0) (op x0 x2)) x0)) = x2))
  have e43 : ∀ (x0 x1 x3 : M), (op (d1 (op (op x0 (op x1 x0)) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 (op x1 x0)) h)) (fun (h : M) => ⟨(op (d1 h x0) x0), (e42 x0 x1 h)⟩) (op (d1 (op (op x0 (op x1 x0)) x3) x0) x0) x3 (e42 x0 x1 (op (op x0 (op x1 x0)) x3))
  have e44 : ∀ (x0 x1 x2 : M), (op (d1 (op (op x0 (op x1 x0)) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e43 x0 x1 x2) : (op (d1 (op (op x0 (op x1 x0)) x2) x0) x0) = x2)
  have e47 : ∀ (x0 x1 : M), (i2 x0 (op (d1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op (d1 x0 x1) x1))) (e42 x1 (d1 x0 x1) x0).symm) : (i2 x0 (op (d1 x0 x1) x1)) = (i2 (op (op x1 (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1))).trans ((e10 x1 (op (d1 x0 x1) x1)) : (i2 (op (op x1 (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1)) = x1))
  have e57 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x0)) (op (d1 x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (d1 h x0) x0)) (fun (h : M) => ⟨(op (op x0 (op x1 x0)) h), (e44 x0 x1 h)⟩) (op (op x0 (op x1 x0)) (op (d1 x3 x0) x0)) x3 (e44 x0 x1 (op (d1 x3 x0) x0))
  obtain ⟨d2, e58⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e60 : ∀ (x0 x1 : M), (op (d1 (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h x1) x1)) (e58 x0 x1)) : (op (d1 (d2 x0 x1) x1) x1) = (op (d1 (op (op x1 (op x0 x1)) x0) x1) x1)).trans ((e44 x1 x0 x0) : (op (d1 (op (op x1 (op x0 x1)) x0) x1) x1) = x0))
  have e61 : ∀ (x0 x1 : M), (d2 (op (d1 x0 x1) x1) x1) = x0 := fun x0 x1 => (((e58 (op (d1 x0 x1) x1) x1) : (d2 (op (d1 x0 x1) x1) x1) = (op (op x1 (op (op (d1 x0 x1) x1) x1)) (op (d1 x0 x1) x1))).trans ((e57 x1 (op (d1 x0 x1) x1) x0) : (op (op x1 (op (op (d1 x0 x1) x1) x1)) (op (d1 x0 x1) x1)) = x0))
  have e71 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (d1 x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (d1 x2 x0) x0))) (e44 x0 x0 x1).symm) : (op (op x0 x1) (op (d1 x2 x0) x0)) = (op (op x0 (op (d1 (op (op x0 (op x0 x0)) x1) x0) x0)) (op (d1 x2 x0) x0))).trans ((e42 x0 (d1 (op (op x0 (op x0 x0)) x1) x0) x2) : (op (op x0 (op (d1 (op (op x0 (op x0 x0)) x1) x0) x0)) (op (d1 x2 x0) x0)) = x2))
  have e83 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e20 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (d1 (i1 x0 x1) x1) x1) x1)).trans ((e61 (i1 x0 x1) x1) : (d2 (op (d1 (i1 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e179 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((e18 x0 (d1 x1 x0)).symm : (d1 x0 (d1 x1 x0)) = (op (op x0 (d1 x1 x0)) (op (d1 x1 x0) x0))).trans ((e71 x0 (d1 x1 x0) x1) : (op (op x0 (d1 x1 x0)) (op (d1 x1 x0) x0)) = x1))
  have e188 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e60 x2 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (d1 (d2 x2 x0) x0) x0))).trans ((e71 x0 x1 (d2 x2 x0)) : (op (op x0 x1) (op (d1 (d2 x2 x0) x0) x0)) = (d2 x2 x0)))
  have e200 : ∀ (x0 x2 : M), (d1 (d1 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d1 h x0), (e179 x0 h)⟩) (d1 (d1 x0 x2) x0) x2 (e179 x0 (d1 x0 x2))
  have e201 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x0) = x1 := fun x0 x1 => ((e200 x0 x1) : (d1 (d1 x0 x1) x0) = x1)
  have e203 : ∀ (x0 x1 : M), (i1 x0 x1) = (d1 x1 x0) := fun x0 x1 => (((e179 x1 (i1 x0 x1)).symm : (i1 x0 x1) = (d1 x1 (d1 (i1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e20 x0 x1)) : (d1 x1 (d1 (i1 x0 x1) x1)) = (d1 x1 x0)))
  have e216 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (d1 x0 x1) (op h x0))) (e201 x0 x1).symm) : (i2 (d1 x0 x1) (op x1 x0)) = (i2 (d1 x0 x1) (op (d1 (d1 x0 x1) x0) x0))).trans ((e47 (d1 x0 x1) x0) : (i2 (d1 x0 x1) (op (d1 (d1 x0 x1) x0) x0)) = x0))
  have e229 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (op x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x1 x0))) (e216 x0 x1).symm) : (op x0 (op x1 x0)) = (op (i2 (d1 x0 x1) (op x1 x0)) (op x1 x0))).trans ((e15 (d1 x0 x1) (op x1 x0)) : (op (i2 (d1 x0 x1) (op x1 x0)) (op x1 x0)) = (i2 (op (d1 x0 x1) (op x1 x0)) (op x1 x0)))).trans ((e32 x0 x1) : (i2 (op (d1 x0 x1) (op x1 x0)) (op x1 x0)) = (op x0 x1)))
  have e241 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 x1 x0) := fun x0 x1 => (((((((e203 x1 x0).symm : (d1 x0 x1) = (i1 x1 x0)).trans ((e83 x1 x0).symm : (i1 x1 x0) = (d2 (op x1 x0) x0))).trans ((e188 x0 x1 (op x1 x0)).symm : (d2 (op x1 x0) x0) = (op (op x0 x1) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e229 x1 x0).symm) : (op (op x0 x1) (op x1 x0)) = (op (op x0 x1) (op x1 (op x0 x1))))).trans ((e229 (op x0 x1) x1) : (op (op x0 x1) (op x1 (op x0 x1))) = (op (op x0 x1) x1))).trans ((e188 x0 x1 x1) : (op (op x0 x1) x1) = (d2 x1 x0)))
  have e242 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = x1 := fun x0 x1 => ((((e241 x0 (d2 x0 x1)).symm : (d2 (d2 x0 x1) x0) = (d1 x0 (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e241 x1 x0).symm) : (d1 x0 (d2 x0 x1)) = (d1 x0 (d1 x1 x0)))).trans ((e179 x0 x1) : (d1 x0 (d1 x1 x0)) = x1))
  have e243 : ∀ (x0 x2 : M), (d2 x0 (d2 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(d2 x0 h), (e242 x0 h)⟩) (d2 x0 (d2 x2 x0)) x2 (e242 x0 (d2 x2 x0))
  have e244 : ∀ (x0 x1 : M), (d2 x0 (d2 x1 x0)) = x1 := fun x0 x1 => ((e243 x0 x1) : (d2 x0 (d2 x1 x0)) = x1)
  have e250 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((((e244 x1 (op x0 x1)).symm : (op x0 x1) = (d2 x1 (d2 (op x0 x1) x1))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e83 x0 x1)) : (d2 x1 (d2 (op x0 x1) x1)) = (d2 x1 (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e203 x0 x1)) : (d2 x1 (i1 x0 x1)) = (d2 x1 (d1 x1 x0)))).trans ((congrArg (fun (h : M) => (d2 x1 h)) (e241 x1 x0)) : (d2 x1 (d1 x1 x0)) = (d2 x1 (d2 x0 x1)))).trans ((e244 x1 x0) : (d2 x1 (d2 x0 x1)) = x0))
  have e253 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => ((((e188 x1 x0 x0).symm : (d2 x0 x1) = (op (op x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e250 x1 x0)) : (op (op x1 x0) x0) = (op x1 x0))).trans ((e250 x1 x0) : (op x1 x0) = x1))
  have e254 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e253 x1 x0).symm : x0 = (d2 x1 x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e253 x0 x1).symm) : (d2 x1 x0) = (d2 (d2 x0 x1) x0))).trans ((e242 x0 x1) : (d2 (d2 x0 x1) x0) = x1))
  intro ua ub
  exact (e254 ua ua).symm.trans (e254 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op x0 x1) (op x1 x0)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

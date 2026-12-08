import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c900 c911)) (op c910 c900)) = (op (op c910 (op c901 c911)) (op c910 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op (op c910 (op c900 c911)) (op c910 c900)) = (op (op c910 (op c901 c911)) (op c910 c901)) := (hyp : (op (op c910 (op c900 c911)) (op c910 c900)) = (op (op c910 (op c901 c911)) (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op (op c910 (op c900 c911)) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op c910 (op c900 c911)) (op c910 c900)) c910) c910) = (op (op (op (op c910 (op c901 c911)) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c901 c911) : (op (op (op (op c910 (op c901 c911)) (op c910 c901)) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op (i1 x3 x1 x2) x2)) (op x1 (i1 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) (op x1 x0))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) (op x1 x0))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x0 x2)) (op x1 x0)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x0 x2)) (op x1 x0)) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x0 x2)) (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x1 x2)) (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op x0 (op x1 x2)) (op x0 x1)) x0 x2) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x0 x2)) (op x1 x0)) := ⟨fun x0 x1 x2 => (op (op x1 (op x0 x2)) (op x1 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op x0 x2)) (op x1 x0)) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op x1 (op x0 x2)) (op x1 x0)) x1 x2) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x0 x2).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) x1)).trans ((e4 x1 x0 x2) : (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) x1) = x0))
  have e18 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e17 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e17 (op x3 x1) x1 x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e17 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e18 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e24 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e17 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e17 (op (op x3 x1) x1) x1 x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e24 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e35 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (op x1 x0)) = (op x1 (op x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e9 x1 x0 x2).symm) : (d2 (d1 x0 x1 x2) (op x1 x0)) = (d2 (op (op x1 (op x0 x2)) (op x1 x0)) (op x1 x0))).trans ((e22 (op x1 (op x0 x2)) (op x1 x0)) : (d2 (op (op x1 (op x0 x2)) (op x1 x0)) (op x1 x0)) = (op x1 (op x0 x2))))
  have e52 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e25 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e55 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e52 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e169 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => ((((e35 x1 x0 x2).symm : (op x0 (op x1 x2)) = (d2 (d1 x1 x0 x2) (op x0 x1))).trans ((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e52 x1 x0 x3 x2).symm) : (d2 (d1 x1 x0 x2) (op x0 x1)) = (d2 (d1 x1 x0 x3) (op x0 x1)))).trans ((e35 x1 x0 x3) : (d2 (d1 x1 x0 x3) (op x0 x1)) = (op x0 (op x1 x3))))
  have e194 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op x1 x2)) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((e169 (d2 x0 (op x1 x2)) x1 x2 x3).symm : (op (d2 x0 (op x1 x2)) (op x1 x3)) = (op (d2 x0 (op x1 x2)) (op x1 x2))).trans ((e21 x0 (op x1 x2)) : (op (d2 x0 (op x1 x2)) (op x1 x2)) = x0))
  have e195 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d2 x1 x2) x3)) = (op x0 x1) := fun x0 x1 x2 x3 => (((e169 x0 (d2 x1 x2) x2 x3).symm : (op x0 (op (d2 x1 x2) x3)) = (op x0 (op (d2 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e21 x1 x2)) : (op x0 (op (d2 x1 x2) x2)) = (op x0 x1)))
  have e278 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op (d2 x1 x2) x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d2 x0 (op (d2 x1 x2) x3)) h)) (e21 x1 x2).symm) : (op (d2 x0 (op (d2 x1 x2) x3)) x1) = (op (d2 x0 (op (d2 x1 x2) x3)) (op (d2 x1 x2) x2))).trans ((e194 x0 (d2 x1 x2) x3 x2) : (op (d2 x0 (op (d2 x1 x2) x3)) (op (d2 x1 x2) x2)) = x0))
  have e352 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (op (d2 x1 x2) x3)) = (d2 x0 x1) := fun x0 x1 x2 x3 => (((e22 (d2 x0 (op (d2 x1 x2) x3)) x1).symm : (d2 x0 (op (d2 x1 x2) x3)) = (d2 (op (d2 x0 (op (d2 x1 x2) x3)) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e278 x0 x1 x2 x3)) : (d2 (op (d2 x0 (op (d2 x1 x2) x3)) x1) x1) = (d2 x0 x1)))
  obtain ⟨d4, e6855⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x0 (d1 x1 x1 x0)) := ⟨fun x0 x1 => (op x0 (d1 x1 x1 x0)), fun x0 x1 => rfl⟩
  have e6856 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1 x0)) = (d4 x0 x1) := fun x0 x1 => ((e6855 x0 x1).symm : (op x0 (d1 x1 x1 x0)) = (d4 x0 x1))
  have e6987 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (d4 x1 x2)) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d2 x0 h) (op x1 x3))) (e6856 x1 x2).symm) : (op (d2 x0 (d4 x1 x2)) (op x1 x3)) = (op (d2 x0 (op x1 (d1 x2 x2 x1))) (op x1 x3))).trans ((e194 x0 x1 (d1 x2 x2 x1) x3) : (op (d2 x0 (op x1 (d1 x2 x2 x1))) (op x1 x3)) = x0))
  have e7973 : ∀ (x0 x1 x2 x3 : M), (op x0 x0) = (d1 x1 (d2 x0 (d4 x1 x2)) x3) := fun x0 x1 x2 x3 => ((((e195 x0 x0 (d4 x1 x2) x1).symm : (op x0 x0) = (op x0 (op (d2 x0 (d4 x1 x2)) x1))).trans ((congrArg (fun (h : M) => (op h (op (d2 x0 (d4 x1 x2)) x1))) (e6987 x0 x1 x2 x3).symm) : (op x0 (op (d2 x0 (d4 x1 x2)) x1)) = (op (op (d2 x0 (d4 x1 x2)) (op x1 x3)) (op (d2 x0 (d4 x1 x2)) x1)))).trans ((e9 (d2 x0 (d4 x1 x2)) x1 x3) : (op (op (d2 x0 (d4 x1 x2)) (op x1 x3)) (op (d2 x0 (d4 x1 x2)) x1)) = (d1 x1 (d2 x0 (d4 x1 x2)) x3)))
  have e9138 : ∀ (x0 x1 x2 x3 : M), (i1 (op x0 x0) (d2 x0 (d4 x1 x2)) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (d2 x0 (d4 x1 x2)) x3)) (e7973 x0 x1 x2 x0)) : (i1 (op x0 x0) (d2 x0 (d4 x1 x2)) x3) = (i1 (d1 x1 (d2 x0 (d4 x1 x2)) x0) (d2 x0 (d4 x1 x2)) x3)).trans ((e55 x1 (d2 x0 (d4 x1 x2)) x0 x3) : (i1 (d1 x1 (d2 x0 (d4 x1 x2)) x0) (d2 x0 (d4 x1 x2)) x3) = x1))
  have e9920 : ∀ (x0 x2 x3 x4 : M), (d2 x0 (d4 (i1 (op x0 x0) x4 x3) x2)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (i1 (op x0 x0) h x3)) (fun (h : M) => ⟨(d2 x0 (d4 h x2)), (e9138 x0 h x2 x3)⟩) (d2 x0 (d4 (i1 (op x0 x0) x4 x3) x2)) x4 (e9138 x0 (i1 (op x0 x0) x4 x3) x2 x3)
  have e9921 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d4 (i1 (op x0 x0) x1 x2) x3)) = x1 := fun x0 x1 x2 x3 => ((e9920 x0 x3 x2 x1) : (d2 x0 (d4 (i1 (op x0 x0) x1 x2) x3)) = x1)
  obtain ⟨d5, e9986⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (i1 (op x1 x1) x0 x0) := ⟨fun x0 x1 => (i1 (op x1 x1) x0 x0), fun x0 x1 => rfl⟩
  have e9988 : ∀ (x0 x1 x2 : M), (d2 x0 (d4 (d5 x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 (d4 h x2))) (e9986 x1 x0)) : (d2 x0 (d4 (d5 x1 x0) x2)) = (d2 x0 (d4 (i1 (op x0 x0) x1 x1) x2))).trans ((e9921 x0 x1 x1 x2) : (d2 x0 (d4 (i1 (op x0 x0) x1 x1) x2)) = x1))
  have e10051 : ∀ (x0 x2 x3 : M), (d4 (d5 (d2 x0 x3) x0) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d4 (d5 h x0) x2), (e9988 x0 h x2)⟩) (d4 (d5 (d2 x0 x3) x0) x2) x3 (e9988 x0 (d2 x0 x3) x2)
  have e10052 : ∀ (x0 x1 x2 : M), (d4 (d5 (d2 x0 x1) x0) x2) = x1 := fun x0 x1 x2 => ((e10051 x0 x2 x1) : (d4 (d5 (d2 x0 x1) x0) x2) = x1)
  have e10167 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e10052 x0 (op (d2 x0 x1) x2) x0).symm : (op (d2 x0 x1) x2) = (d4 (d5 (d2 x0 (op (d2 x0 x1) x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d4 (d5 h x0) x0)) (e352 x0 x0 x1 x2)) : (d4 (d5 (d2 x0 (op (d2 x0 x1) x2)) x0) x0) = (d4 (d5 (d2 x0 x0) x0) x0))).trans ((e10052 x0 x0 x0) : (d4 (d5 (d2 x0 x0) x0) x0) = x0))
  have e10275 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e9921 x2 x0 x0 x0).symm) : (op x0 x1) = (op (d2 x2 (d4 (i1 (op x2 x2) x0 x0) x0)) x1)).trans ((e10167 x2 (d4 (i1 (op x2 x2) x0 x0) x0) x1) : (op (d2 x2 (d4 (i1 (op x2 x2) x0 x0) x0)) x1) = x2))
  intro ua ub
  exact (e10275 ua ua ua).symm.trans (e10275 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

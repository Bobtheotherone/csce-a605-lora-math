import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op (op x1 x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op (op x1 x1) (op x2 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c910 (op (op c910 c910) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 (op (op c910 c910) (op c900 c910)))))) s2_4) : (op c910 (op (op c900 c910) (op c910 (op (op c910 c910) (op c900 c910))))) = (op c910 (op (op c901 c910) (op c910 (op (op c910 c910) (op c900 c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 c910) (op c910 (op (op c910 c910) (op c900 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 x0))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) h))))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) x2)))) = (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op (i1 x2 x0) x0)))))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op (i1 x2 x0) x0))))) = x1))
    have s4_18 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_11 x0 x0 x0).symm) : (op x0 (op (op x1 x0) x0)) = (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x0 (op (op x0 x0) x0))))))).trans ((s4_11 x0 x1 (op x0 (op (op x0 x0) x0))) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x0 (op (op x0 x0) x0)))))) = x1))
    have s4_20 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (s4_6 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op (op (i1 x1 x0) x0) x0))).trans ((s4_18 x0 (i1 x1 x0)) : (op x0 (op (op (i1 x1 x0) x0) x0)) = (i1 x1 x0)))
    have s4_26 : ∀ (x0 x1 : M), (i1 (i1 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((s4_20 x1 (i1 x0 x1)).symm : (i1 (i1 x0 x1) x1) = (op x1 (op (i1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (s4_6 x0 x1)) : (op x1 (op (i1 x0 x1) x1)) = (op x1 x0)))
    have s4_37 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (s4_26 x1 x0).symm) : (op (op x0 x1) x0) = (op (i1 (i1 x1 x0) x0) x0)).trans ((s4_6 (i1 x1 x0) x0) : (op (i1 (i1 x1 x0) x0) x0) = (i1 x1 x0)))
    have s4_51 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_37 c910 c900).symm : (i1 c900 c910) = (op (op c910 c900) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s4_8) : (op (op c910 c900) c910) = (op (op c910 c901) c910))).trans ((s4_37 c910 c901) : (op (op c910 c901) c910) = (i1 c901 c910)))
    have s4_59 : c900 = c901 := ((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s4_51) : (op (i1 c900 c910) c910) = (op (i1 c901 c910) c910))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) c910) = c901))
    exact (s4_59 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 x0))))) = x1)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e37 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e36 x0 x1).symm : (op (op x0 x0) (op x1 x0)) = (d1 x0 x1))
  have e44 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0 (i1 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e15 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op (i1 x1 x0) x0))).trans ((e37 x0 (i1 x1 x0)) : (op (op x0 x0) (op (i1 x1 x0) x0)) = (d1 x0 (i1 x1 x0))))
  have e53 : ∀ (x0 x1 : M), (d1 x0 (i1 (i2 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => (((e44 x0 (i2 x1 (op x0 x0))).symm : (d1 x0 (i1 (i2 x1 (op x0 x0)) x0)) = (op (op x0 x0) (i2 x1 (op x0 x0)))).trans ((e17 (op x0 x0) x1) : (op (op x0 x0) (i2 x1 (op x0 x0))) = x1))
  obtain ⟨d2, e66⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i1 (i2 x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (i1 (i2 x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e68 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e66 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i1 (i2 x1 (op x0 x0)) x0))).trans ((e53 x0 x1) : (d1 x0 (i1 (i2 x1 (op x0 x0)) x0)) = x1))
  have e230 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (d1 x0 x2)))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 (d1 x0 h))))) (e16 x2 x0).symm) : (op x0 (op (op x1 x0) (op x0 (d1 x0 x2)))) = (op x0 (op (op x1 x0) (op x0 (d1 x0 (i1 (op x2 x0) x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (e44 x0 (op x2 x0)).symm) : (op x0 (op (op x1 x0) (op x0 (d1 x0 (i1 (op x2 x0) x0))))) = (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 x0))))))).trans ((e14 x0 x1 x2) : (op x0 (op (op x1 x0) (op x0 (op (op x0 x0) (op x2 x0))))) = x1))
  obtain ⟨d3, e232⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 (d1 x1 x0))) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 (d1 x1 x0))), fun x0 x1 => rfl⟩
  have e234 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e232 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (op (op x1 x0) (op x0 (d1 x0 x1))))).trans ((e230 x0 x1 x1) : (op x0 (op (op x1 x0) (op x0 (d1 x0 x1)))) = x1))
  have e248 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (e68 x0 x2).symm) : (op x0 (op (op x1 x0) (op x0 x2))) = (op x0 (op (op x1 x0) (op x0 (d1 x0 (d2 x2 x0)))))).trans ((e230 x0 x1 (d2 x2 x0)) : (op x0 (op (op x1 x0) (op x0 (d1 x0 (d2 x2 x0))))) = x1))
  have e387 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e234 x0 x2).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op x0 (d3 x2 x0))))).trans ((e248 x0 x1 (d3 x2 x0)) : (op x0 (op (op x1 x0) (op x0 (d3 x2 x0)))) = x1))
  have e419 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e234 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (d3 x1 (op x2 x0))))).trans ((e387 x0 x2 (d3 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (d3 x1 (op x2 x0)))) = x2))
  intro ua ub
  exact (e419 ua ua ua).symm.trans (e419 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) x1) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) x1) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

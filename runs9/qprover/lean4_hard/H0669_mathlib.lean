import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) (op x0 x0)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x2)) x0) (op x2 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x2)) x0) (op x2 x2)) x0) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 (op c900 c900)) c900) (op c900 c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 h) c900) (op c900 c900)) c900) c900)) s2_4) : (op (op (op (op (op c900 (op c900 c900)) c900) (op c900 c900)) c900) c900) = (op (op (op (op (op c900 (op c901 c901)) c900) (op c900 c900)) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 (op c901 c901)) c900) h) c900) c900)) s2_4) : (op (op (op (op (op c900 (op c901 c901)) c900) (op c900 c900)) c900) c900) = (op (op (op (op (op c900 (op c901 c901)) c900) (op c901 c901)) c900) c900))).trans ((s2_3 c900 c901 c901) : (op (op (op (op (op c900 (op c901 c901)) c900) (op c901 c901)) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x2)) x0) (op x2 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x2)) x0) (op x2 x2)) x0) x0) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 (op x2 x0)) x1) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 (op x2 x0)) x1) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) (op x2 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e13 x2 x0 x1).symm : (op (op (op x0 (op x1 x2)) x0) (op x2 x2)) = (d1 x2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (d1 (i1 x1) x0 (i1 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e7 x1).symm) : (op (op (op x0 x1) x0) x1) = (op (op (op x0 x1) x0) (op (i1 x1) (i1 x1)))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) (op (i1 x1) (i1 x1)))) (e7 x1).symm) : (op (op (op x0 x1) x0) (op (i1 x1) (i1 x1))) = (op (op (op x0 (op (i1 x1) (i1 x1))) x0) (op (i1 x1) (i1 x1))))).trans ((e14 x0 (i1 x1) (i1 x1)) : (op (op (op x0 (op (i1 x1) (i1 x1))) x0) (op (i1 x1) (i1 x1))) = (d1 (i1 x1) x0 (i1 x1))))
  have e22 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (i1 x2))) x0) x2) = (d1 (i1 x2) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 (i1 x2))) x0) h)) (e7 x2).symm) : (op (op (op x0 (op x1 (i1 x2))) x0) x2) = (op (op (op x0 (op x1 (i1 x2))) x0) (op (i1 x2) (i1 x2)))).trans ((e14 x0 x1 (i1 x2)) : (op (op (op x0 (op x1 (i1 x2))) x0) (op (i1 x2) (i1 x2))) = (d1 (i1 x2) x0 x1)))
  have e41 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e14 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op (op x1 (op x2 x0)) x1) (op x0 x0)) x1) x1)).trans ((e6 x1 x2 x0) : (op (op (op (op (op x1 (op x2 x0)) x1) (op x0 x0)) x1) x1) = x0))
  have e42 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e41 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e41 (op x3 x1) x1 x2)
  obtain ⟨d2, e43⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 x0 x1) := fun x0 x1 => ((e43 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d2 x0 x1))
  have e45 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e43 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e41 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e46 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e43 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e42 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e48 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e41 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e41 (op (op x3 x1) x1) x1 x2)
  have e49 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e48 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e67 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e46 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e41 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) x1) x1) = (d2 x0 x1)))
  have e73 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e46 (d1 x0 x1 x0) x1).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e44 x0 x1)) : (d2 (op (d1 x0 x1 x0) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e91 : ∀ (x0 x1 : M), (d1 (d1 (i1 x0) x0 (i1 x0)) x0 x1) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0 x1)) (e21 x0 x0).symm) : (d1 (d1 (i1 x0) x0 (i1 x0)) x0 x1) = (d1 (op (op (op x0 x0) x0) x0) x0 x1)).trans ((e49 (op x0 x0) x0 x1) : (d1 (op (op (op x0 x0) x0) x0) x0 x1) = (op x0 x0)))
  have e93 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0) x0 x1) x0 x2) = (op x0 (op x1 (i1 x0))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e22 x0 x1 x0).symm) : (d1 (d1 (i1 x0) x0 x1) x0 x2) = (d1 (op (op (op x0 (op x1 (i1 x0))) x0) x0) x0 x2)).trans ((e49 (op x0 (op x1 (i1 x0))) x0 x2) : (d1 (op (op (op x0 (op x1 (i1 x0))) x0) x0) x0 x2) = (op x0 (op x1 (i1 x0)))))
  have e130 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((e46 (d1 x0 x1 x2) x1).symm : (d1 x0 x1 x2) = (d2 (op (d1 x0 x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e67 x0 x1 x2)) : (d2 (op (d1 x0 x1 x2) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e148 : ∀ (x0 x1 : M), (d1 (d2 (d2 (i1 x0) x0) x0) x0 x1) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0 x1)) (e73 (i1 x0) x0).symm) : (d1 (d2 (d2 (i1 x0) x0) x0) x0 x1) = (d1 (d1 (i1 x0) x0 (i1 x0)) x0 x1)).trans ((e91 x0 x1) : (d1 (d1 (i1 x0) x0 (i1 x0)) x0 x1) = (op x0 x0)))
  have e153 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0) x0 x1) x0 x2) = (op x0 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e130 (i1 x0) x0 x1)) : (d1 (d1 (i1 x0) x0 x1) x0 x2) = (d1 (d2 (d2 (i1 x0) x0) x0) x0 x2)).trans ((e148 x0 x2) : (d1 (d2 (d2 (i1 x0) x0) x0) x0 x2) = (op x0 x0)))
  have e678 : ∀ (x0 x1 : M), (op x0 (op x1 (i1 x0))) = (op x0 x0) := fun x0 x1 => (((e93 x0 x1 x0).symm : (op x0 (op x1 (i1 x0))) = (d1 (d1 (i1 x0) x0 x1) x0 x0)).trans ((e153 x0 x1 x0) : (d1 (d1 (i1 x0) x0 x1) x0 x0) = (op x0 x0)))
  have e684 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => (((e678 x0 (d2 x1 (i1 x0))).symm : (op x0 x0) = (op x0 (op (d2 x1 (i1 x0)) (i1 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e45 x1 (i1 x0))) : (op x0 (op (d2 x1 (i1 x0)) (i1 x0))) = (op x0 x1)))
  have e699 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e684 x0 x1).symm) : (i1 (op x0 x1)) = (i1 (op x0 x0))).trans ((e8 x0) : (i1 (op x0 x0)) = x0))
  have e700 : ∀ (x0 x1 : M), (op (i1 x0) x1) = x0 := fun x0 x1 => (((e684 (i1 x0) x1).symm : (op (i1 x0) x1) = (op (i1 x0) (i1 x0))).trans ((e7 x0) : (op (i1 x0) (i1 x0)) = x0))
  have e738 : ∀ (x0 x1 : M), (d2 x0 x1) = (i1 x0) := fun x0 x1 => (((e699 (d2 x0 x1) x1).symm : (d2 x0 x1) = (i1 (op (d2 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e45 x0 x1)) : (i1 (op (d2 x0 x1) x1)) = (i1 x0)))
  have e740 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (i1 (d2 x0 x1)) := fun x0 x1 x2 => (((e699 (d1 x0 x1 x2) x1).symm : (d1 x0 x1 x2) = (i1 (op (d1 x0 x1 x2) x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e67 x0 x1 x2)) : (i1 (op (d1 x0 x1 x2) x1)) = (i1 (d2 x0 x1))))
  have e777 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e699 x0 x2).symm) : (op x0 x1) = (op (i1 (op x0 x2)) x1)).trans ((e700 (op x0 x2) x1) : (op (i1 (op x0 x2)) x1) = (op x0 x2)))
  have e813 : ∀ (x0 x1 x2 : M), (op x0 x0) = (op x0 (op x1 x2)) := fun x0 x1 x2 => (((e678 x0 x1).symm : (op x0 x0) = (op x0 (op x1 (i1 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e777 x1 (i1 x0) x2)) : (op x0 (op x1 (i1 x0))) = (op x0 (op x1 x2))))
  have e863 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (i1 (i1 x0)) := fun x0 x1 x2 => (((e740 x0 x1 x2) : (d1 x0 x1 x2) = (i1 (d2 x0 x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e738 x0 x1)) : (i1 (d2 x0 x1)) = (i1 (i1 x0))))
  have e877 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 (i1 (i1 x1))) := fun x0 x1 => ((((e813 x0 (op (op x0 (op x0 x1)) x0) (op x1 x1)) : (op x0 x0) = (op x0 (op (op (op x0 (op x0 x1)) x0) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e14 x0 x0 x1)) : (op x0 (op (op (op x0 (op x0 x1)) x0) (op x1 x1))) = (op x0 (d1 x1 x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e863 x1 x0 x0)) : (op x0 (d1 x1 x0 x0)) = (op x0 (i1 (i1 x1)))))
  have e1015 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 (i1 (i1 x2))) := fun x0 x1 x2 => (((e684 x0 x1).symm : (op x0 x1) = (op x0 x0)).trans ((e877 x0 x2) : (op x0 x0) = (op x0 (i1 (i1 x2)))))
  have e1195 : ∀ (x0 x1 : M), (op x0 x1) = (i1 (i1 (i1 x1))) := fun x0 x1 => ((((((congrArg (fun (h : M) => (op h x1)) (e700 x0 x0).symm) : (op x0 x1) = (op (op (i1 x0) x0) x1)).trans ((congrArg (fun (h : M) => (op (op h x0) x1)) (e700 (i1 x0) x1).symm) : (op (op (i1 x0) x0) x1) = (op (op (op (i1 (i1 x0)) x1) x0) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e1015 (op (i1 (i1 x0)) x1) x0 x0)) : (op (op (op (i1 (i1 x0)) x1) x0) x1) = (op (op (op (i1 (i1 x0)) x1) (i1 (i1 x0))) x1))).trans ((e21 (i1 (i1 x0)) x1) : (op (op (op (i1 (i1 x0)) x1) (i1 (i1 x0))) x1) = (d1 (i1 x1) (i1 (i1 x0)) (i1 x1)))).trans ((e863 (i1 x1) (i1 (i1 x0)) (i1 x1)) : (d1 (i1 x1) (i1 (i1 x0)) (i1 x1)) = (i1 (i1 (i1 x1)))))
  have e1247 : ∀ (x0 x1 : M), (i1 (i1 (i1 (i1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e1195 x1 x0).symm) : (i1 (i1 (i1 (i1 x0)))) = (i1 (op x1 x0))).trans ((e699 x1 x0) : (i1 (op x1 x0)) = x1))
  intro ua ub
  exact (e1247 ua ua).symm.trans (e1247 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

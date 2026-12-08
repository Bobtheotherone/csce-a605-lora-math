import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x1) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x1) (op x0 x0)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) x0) (op x2 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) x0) (op x2 x2)) x0) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 (op c900 c900)) c900) (op c900 c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 (op c900 c900)) c900) h) c900) c900)) s2_4) : (op (op (op (op (op c900 (op c900 c900)) c900) (op c900 c900)) c900) c900) = (op (op (op (op (op c900 (op c900 c900)) c900) (op c901 c901)) c900) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op (op c900 (op c900 c900)) c900) (op c901 c901)) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) x0) (op x2 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) x0) (op x2 x2)) x0) x0) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 (op x2 x1)) x1) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 (op x2 x1)) x1) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x0)) x0) (op x2 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e13 x2 x0 x1).symm : (op (op (op x0 (op x1 x0)) x0) (op x2 x2)) = (d1 x2 x0 x1))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x0)) x0) x2) = (d1 (i1 x2) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x0)) x0) h)) (e7 x2).symm) : (op (op (op x0 (op x1 x0)) x0) x2) = (op (op (op x0 (op x1 x0)) x0) (op (i1 x2) (i1 x2)))).trans ((e14 x0 x1 (i1 x2)) : (op (op (op x0 (op x1 x0)) x0) (op (i1 x2) (i1 x2))) = (d1 (i1 x2) x0 x1)))
  have e34 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d1 h x1 x2) x1) x1)) (e8 x0).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (d1 (i1 (op x0 x0)) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e24 x1 x2 (op x0 x0)).symm) : (op (op (d1 (i1 (op x0 x0)) x1 x2) x1) x1) = (op (op (op (op (op x1 (op x2 x1)) x1) (op x0 x0)) x1) x1))).trans ((e6 x1 x2 x0) : (op (op (op (op (op x1 (op x2 x1)) x1) (op x0 x0)) x1) x1) = x0))
  have e35 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e34 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e34 (op x3 x1) x1 x2)
  obtain ⟨d2, e36⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e36 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e34 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e39 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e36 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e35 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e35 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e41 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e34 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e34 (op (op x3 x1) x1) x1 x2)
  have e42 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e41 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e50 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e39 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e34 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) x1) x1) = (d2 x0 x1)))
  have e58 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e39 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d2 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e40 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d2 x0 x1)))
  have e62 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0) x0 x1) x0 x2) = (op x0 (op x1 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e24 x0 x1 x0).symm) : (d1 (d1 (i1 x0) x0 x1) x0 x2) = (d1 (op (op (op x0 (op x1 x0)) x0) x0) x0 x2)).trans ((e42 (op x0 (op x1 x0)) x0 x2) : (d1 (op (op (op x0 (op x1 x0)) x0) x0) x0 x2) = (op x0 (op x1 x0))))
  have e64 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e34 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e42 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e198 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = (op x0 (op x2 x0)) := fun x0 x1 x2 => ((((e62 x0 x1 x0).symm : (op x0 (op x1 x0)) = (d1 (d1 (i1 x0) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e64 (i1 x0) x0 x2 x1).symm) : (d1 (d1 (i1 x0) x0 x1) x0 x0) = (d1 (d1 (i1 x0) x0 x2) x0 x0))).trans ((e62 x0 x2 x0) : (d1 (d1 (i1 x0) x0 x2) x0 x0) = (op x0 (op x2 x0))))
  have e211 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 (op x2 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e38 x1 x0).symm) : (op x0 x1) = (op x0 (op (d2 x1 x0) x0))).trans ((e198 x0 (d2 x1 x0) x2) : (op x0 (op (d2 x1 x0) x0)) = (op x0 (op x2 x0))))
  have e230 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e38 x1 x0).symm) : (op x0 x1) = (op x0 (op (d2 x1 x0) x0))).trans ((e211 x0 x2 (d2 x1 x0)).symm : (op x0 (op (d2 x1 x0) x0)) = (op x0 x2)))
  have e251 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e230 x0 x0 x1).symm) : (i1 (op x0 x1)) = (i1 (op x0 x0))).trans ((e8 x0) : (i1 (op x0 x0)) = x0))
  have e252 : ∀ (x0 x1 : M), (op (i1 x0) x1) = x0 := fun x0 x1 => (((e230 (i1 x0) (i1 x0) x1).symm : (op (i1 x0) x1) = (op (i1 x0) (i1 x0))).trans ((e7 x0) : (op (i1 x0) (i1 x0)) = x0))
  have e275 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e251 x0 x1).symm) : (op x0 x0) = (op x0 (i1 (op x0 x1)))).trans ((congrArg (fun (h : M) => (op h (i1 (op x0 x1)))) (e251 x0 x1).symm) : (op x0 (i1 (op x0 x1))) = (op (i1 (op x0 x1)) (i1 (op x0 x1))))).trans ((e7 (op x0 x1)) : (op (i1 (op x0 x1)) (i1 (op x0 x1))) = (op x0 x1)))
  have e277 : ∀ (x0 x1 : M), (d2 x0 x1) = (i1 x0) := fun x0 x1 => (((e251 (d2 x0 x1) x1).symm : (d2 x0 x1) = (i1 (op (d2 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e38 x0 x1)) : (i1 (op (d2 x0 x1) x1)) = (i1 x0)))
  have e280 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (i1 (d2 x0 x1)) := fun x0 x1 x2 => (((e251 (d1 x0 x1 x2) x1).symm : (d1 x0 x1 x2) = (i1 (op (d1 x0 x1 x2) x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e50 x0 x1 x2)) : (i1 (op (d1 x0 x1 x2) x1)) = (i1 (d2 x0 x1))))
  have e296 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) x1) = (i1 x0) := fun x0 x1 => ((((((((congrArg (fun (h : M) => (op (op h x0) x1)) (e275 x0 (op x0 x0))) : (op (op (op x0 x0) x0) x1) = (op (op (op x0 (op x0 x0)) x0) x1)).trans ((e275 (op (op x0 (op x0 x0)) x0) x1).symm : (op (op (op x0 (op x0 x0)) x0) x1) = (op (op (op x0 (op x0 x0)) x0) (op (op x0 (op x0 x0)) x0)))).trans ((e24 x0 x0 (op (op x0 (op x0 x0)) x0)) : (op (op (op x0 (op x0 x0)) x0) (op (op x0 (op x0 x0)) x0)) = (d1 (i1 (op (op x0 (op x0 x0)) x0)) x0 x0))).trans ((congrArg (fun (h : M) => (d1 (i1 (op h x0)) x0 x0)) (e275 x0 (op x0 x0)).symm) : (d1 (i1 (op (op x0 (op x0 x0)) x0)) x0 x0) = (d1 (i1 (op (op x0 x0) x0)) x0 x0))).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e251 (op x0 x0) x0)) : (d1 (i1 (op (op x0 x0) x0)) x0 x0) = (d1 (op x0 x0) x0 x0))).trans ((e58 x0 x0 x0) : (d1 (op x0 x0) x0 x0) = (d2 x0 x0))).trans ((e277 x0 x0) : (d2 x0 x0) = (i1 x0)))
  have e402 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (i1 (i1 x0)) := fun x0 x1 x2 => (((e280 x0 x1 x2) : (d1 x0 x1 x2) = (i1 (d2 x0 x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e277 x0 x1)) : (i1 (d2 x0 x1)) = (i1 (i1 x0))))
  have e626 : ∀ (x0 x1 : M), (op x0 x1) = (i1 (i1 (i1 x1))) := fun x0 x1 => ((((((congrArg (fun (h : M) => (op h x1)) (e252 x0 (i1 x0)).symm) : (op x0 x1) = (op (op (i1 x0) (i1 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e275 (i1 x0) (op (op x0 x0) x0))) : (op (op (i1 x0) (i1 x0)) x1) = (op (op (i1 x0) (op (op x0 x0) x0)) x1))).trans ((congrArg (fun (h : M) => (op (op h (op (op x0 x0) x0)) x1)) (e296 x0 (op x0 (op (op x0 x0) x0))).symm) : (op (op (i1 x0) (op (op x0 x0) x0)) x1) = (op (op (op (op (op x0 x0) x0) (op x0 (op (op x0 x0) x0))) (op (op x0 x0) x0)) x1))).trans ((e24 (op (op x0 x0) x0) x0 x1) : (op (op (op (op (op x0 x0) x0) (op x0 (op (op x0 x0) x0))) (op (op x0 x0) x0)) x1) = (d1 (i1 x1) (op (op x0 x0) x0) x0))).trans ((e402 (i1 x1) (op (op x0 x0) x0) x0) : (d1 (i1 x1) (op (op x0 x0) x0) x0) = (i1 (i1 (i1 x1)))))
  have e667 : ∀ (x0 x1 : M), (i1 (i1 (i1 (i1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e626 x1 x0).symm) : (i1 (i1 (i1 (i1 x0)))) = (i1 (op x1 x0))).trans ((e251 x1 x0) : (i1 (op x1 x0)) = x1))
  intro ua ub
  exact (e667 ua ua).symm.trans (e667 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x1) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

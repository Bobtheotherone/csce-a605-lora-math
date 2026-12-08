import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x1 x2)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x1 x2)) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) (op c910 c900)) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op h (op c910 c900)) (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) (op c910 c900)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op c910 c900)) (op c910 c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) (op c910 c900)) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c901) (op c910 c900)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op c910 c900)) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op (op c910 c901) (op c910 c900)) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x1)) x0) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e23 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i1 x2 x0)) = (op (op x0 x1) x2) := fun x0 x1 x2 => (((e15 x0 x1 (i1 x2 x0)).symm : (d1 x0 x1 (i1 x2 x0)) = (op (op x0 x1) (op x0 (i1 x2 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e7 x0 x2)) : (op (op x0 x1) (op x0 (i1 x2 x0))) = (op (op x0 x1) x2)))
  have e24 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x1)) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x1))) (e15 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (op x0 x1)) = (i1 (op (op x0 x1) (op x0 x2)) (op x0 x1))).trans ((e8 (op x0 x1) (op x0 x2)) : (i1 (op (op x0 x1) (op x0 x2)) (op x0 x1)) = (op x0 x2)))
  have e59 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x0 x1)) x0) x0)) (e15 x0 x1 x2).symm) : (op (op (op (d1 x0 x1 x2) (op x0 x1)) x0) x0) = (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x1)) x0) x0)).trans ((e6 x0 x1 x2) : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x1)) x0) x0) = x1))
  have e60 : ∀ (x0 x2 x3 : M), (op (op (d1 x0 (op x3 x0) x2) (op x0 (op x3 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (d1 x0 h x2) (op x0 h)) x0), (e59 x0 h x2)⟩) (op (op (d1 x0 (op x3 x0) x2) (op x0 (op x3 x0))) x0) x3 (e59 x0 (op x3 x0) x2)
  obtain ⟨d2, e61⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x1 x0 x0) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (d1 x1 x0 x0) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e63 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e61 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x1 x0 x0) (op x1 x0)) x1) x1)).trans ((e59 x1 x0 x0) : (op (op (op (d1 x1 x0 x0) (op x1 x0)) x1) x1) = x0))
  have e64 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e61 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 x1 (op x0 x1) (op x0 x1)) (op x1 (op x0 x1))) x1)).trans ((e60 x1 (op x0 x1) x0) : (op (op (d1 x1 (op x0 x1) (op x0 x1)) (op x1 (op x0 x1))) x1) = x0))
  have e66 : ∀ (x0 x2 x3 : M), (op (d1 x0 (op (op x3 x0) x0) x2) (op x0 (op (op x3 x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (d1 x0 h x2) (op x0 h)), (e59 x0 h x2)⟩) (op (d1 x0 (op (op x3 x0) x0) x2) (op x0 (op (op x3 x0) x0))) x3 (e59 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e67⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x1 x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x1 x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e68 : ∀ (x0 x1 : M), (op (d1 x0 x1 x1) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e67 x1 x0).symm : (op (d1 x0 x1 x1) (op x0 x1)) = (d3 x1 x0))
  have e69 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e67 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op (d1 x1 x0 x0) (op x1 x0)) x1) x1)).trans ((e59 x1 x0 x0) : (op (op (op (d1 x1 x0 x0) (op x1 x0)) x1) x1) = x0))
  have e70 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e67 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (d1 x1 (op (op x0 x1) x1) (op (op x0 x1) x1)) (op x1 (op (op x0 x1) x1)))).trans ((e66 x1 (op (op x0 x1) x1) x0) : (op (d1 x1 (op (op x0 x1) x1) (op (op x0 x1) x1)) (op x1 (op (op x0 x1) x1))) = x0))
  have e100 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x1))) (e7 x1 x0).symm) : (d2 x0 (i1 x0 x1)) = (d2 (op x1 (i1 x0 x1)) (i1 x0 x1))).trans ((e64 x1 (i1 x0 x1)) : (d2 (op x1 (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e118 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e64 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (d2 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e69 x0 x1)) : (d2 (op (op (d3 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e124 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 x2 => (((e70 (op (d1 x0 x1 x2) (op x0 x1)) x0).symm : (op (d1 x0 x1 x2) (op x0 x1)) = (d3 (op (op (op (d1 x0 x1 x2) (op x0 x1)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e59 x0 x1 x2)) : (d3 (op (op (op (d1 x0 x1 x2) (op x0 x1)) x0) x0) x0) = (d3 x1 x0)))
  have e126 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e63 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x0 x1) x1) x1) x1)).trans ((e70 (d2 x0 x1) x1) : (d3 (op (op (d2 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e142 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (d3 (i1 x0 x1) x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op h x0) x0)) (e7 x1 x0).symm) : (op (op x0 x0) x0) = (op (op (op x1 (i1 x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e23 x1 (i1 x0 x1) x0).symm) : (op (op (op x1 (i1 x0 x1)) x0) x0) = (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) h)) (e7 x1 x0).symm) : (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) x0) = (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) (op x1 (i1 x0 x1))))).trans ((e68 x1 (i1 x0 x1)) : (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) (op x1 (i1 x0 x1))) = (d3 (i1 x0 x1) x1)))
  have e174 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d3 x0 x1))) (e118 x0 x1).symm) : (i1 (d2 x0 x1) (d3 x0 x1)) = (i1 (op (d3 x0 x1) x1) (d3 x0 x1))).trans ((e8 (d3 x0 x1) x1) : (i1 (op (d3 x0 x1) x1) (d3 x0 x1)) = x1))
  have e193 : ∀ (x0 x1 : M), (i1 x0 (d3 x1 (i1 x1 x0))) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d3 x1 (i1 x1 x0)))) (e100 x1 x0).symm) : (i1 x0 (d3 x1 (i1 x1 x0))) = (i1 (d2 x1 (i1 x1 x0)) (d3 x1 (i1 x1 x0)))).trans ((e174 x1 (i1 x1 x0)) : (i1 (d2 x1 (i1 x1 x0)) (d3 x1 (i1 x1 x0))) = (i1 x1 x0)))
  have e212 : ∀ (x0 x1 : M), (d3 (d3 (i1 x0 x1) x1) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x0)) (e142 x0 x1).symm) : (d3 (d3 (i1 x0 x1) x1) x0) = (d3 (op (op x0 x0) x0) x0)).trans ((e126 (op x0 x0) x0) : (d3 (op (op x0 x0) x0) x0) = (d2 (op x0 x0) x0))).trans ((e64 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e214 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) (op x1 x0)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d3 h x1) (op x1 x0))) (e8 x1 x0).symm) : (d3 (d3 x0 x1) (op x1 x0)) = (d3 (d3 (i1 (op x1 x0) x1) x1) (op x1 x0))).trans ((e212 (op x1 x0) x1) : (d3 (d3 (i1 (op x1 x0) x1) x1) (op x1 x0)) = (op x1 x0)))
  have e499 : ∀ (x0 x1 x2 : M), (i1 (d3 x0 x1) (d1 x1 x0 x2)) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 x1 x0 x2))) (e124 x1 x0 x2).symm) : (i1 (d3 x0 x1) (d1 x1 x0 x2)) = (i1 (op (d1 x1 x0 x2) (op x1 x0)) (d1 x1 x0 x2))).trans ((e8 (d1 x1 x0 x2) (op x1 x0)) : (i1 (op (d1 x1 x0 x2) (op x1 x0)) (d1 x1 x0 x2)) = (op x1 x0)))
  have e647 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((((e24 x0 x2 x1).symm : (op x0 x1) = (i1 (d1 x0 x2 x1) (op x0 x2))).trans ((congrArg (fun (h : M) => (i1 (d1 x0 x2 x1) h)) (e214 x2 x0).symm) : (i1 (d1 x0 x2 x1) (op x0 x2)) = (i1 (d1 x0 x2 x1) (d3 (d3 x2 x0) (op x0 x2))))).trans ((congrArg (fun (h : M) => (i1 (d1 x0 x2 x1) (d3 (d3 x2 x0) h))) (e499 x2 x0 x1).symm) : (i1 (d1 x0 x2 x1) (d3 (d3 x2 x0) (op x0 x2))) = (i1 (d1 x0 x2 x1) (d3 (d3 x2 x0) (i1 (d3 x2 x0) (d1 x0 x2 x1)))))).trans ((e193 (d1 x0 x2 x1) (d3 x2 x0)) : (i1 (d1 x0 x2 x1) (d3 (d3 x2 x0) (i1 (d3 x2 x0) (d1 x0 x2 x1)))) = (i1 (d3 x2 x0) (d1 x0 x2 x1)))).trans ((e499 x2 x0 x1) : (i1 (d3 x2 x0) (d1 x0 x2 x1)) = (op x0 x2)))
  have e666 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e647 x0 (i1 x2 x0) x1).symm : (op x0 x1) = (op x0 (i1 x2 x0))).trans ((e7 x0 x2) : (op x0 (i1 x2 x0)) = x2))
  intro ua ub
  exact (e666 ua ua ua).symm.trans (e666 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x1 x2)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

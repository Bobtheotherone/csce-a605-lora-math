import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x0 x2)) x0) x1) (op (op x3 x1) x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x0 x2)) x0) x1) (op (op x3 x1) x3)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c900 c911)) c900) = (op (op c910 (op c901 c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x1) x0) (op (op x3 x0) x3)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 (op x1 x2)) x1) x0) (op (op x3 x0) x3)) x0) = x1)
    have s2_4 : (op (op c910 (op c900 c911)) c900) = (op (op c910 (op c901 c911)) c901) := (hyp : (op (op c910 (op c900 c911)) c900) = (op (op c910 (op c901 c911)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911 c900).symm : c900 = (op (op (op (op (op c910 (op c900 c911)) c900) c910) (op (op c900 c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op h c910) (op (op c900 c910) c900)) c910)) s2_4) : (op (op (op (op (op c910 (op c900 c911)) c900) c910) (op (op c900 c910) c900)) c910) = (op (op (op (op (op c910 (op c901 c911)) c901) c910) (op (op c900 c910) c900)) c910))).trans ((s2_3 c910 c901 c911 c900) : (op (op (op (op (op c910 (op c901 c911)) c901) c910) (op (op c900 c910) c900)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op (i1 x3 x1 x2) x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x0 x2)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x0 x2)) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x0 x2)) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x1) x0) (op (op x3 x0) x3)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 (op x1 x2)) x1) x0) (op (op x3 x0) x3)) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x1 x2)) x1) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op x0 (op x1 x2)) x1) x0 x2) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x0 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x0 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op x0 (op x1 x2)) x1) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op x0 x2)) x0) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op x1 (op x0 x2)) x0) x1 x2) = x0))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2) x1) (op (op x3 x1) x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h x1) (op (op x3 x1) x3)) x1)) (e9 x1 x0 x2).symm) : (op (op (op (d1 x0 x1 x2) x1) (op (op x3 x1) x3)) x1) = (op (op (op (op (op x1 (op x0 x2)) x0) x1) (op (op x3 x1) x3)) x1)).trans ((e4 x1 x0 x2 x3) : (op (op (op (op (op x1 (op x0 x2)) x0) x1) (op (op x3 x1) x3)) x1) = x0))
  have e17 : ∀ (x1 x2 x3 x4 : M), (op (op (d1 (op x4 x1) x1 x2) x1) (op (op x3 x1) x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (d1 h x1 x2) x1) (op (op x3 x1) x3)), (e16 h x1 x2 x3)⟩) (op (op (d1 (op x4 x1) x1 x2) x1) (op (op x3 x1) x3)) x4 (e16 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) x1) (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) x1) (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (op (d1 x0 x1 x0) x1) (op (op x0 x1) x0)) = (d2 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (op (d1 x0 x1 x0) x1) (op (op x0 x1) x0)) = (d2 x0 x1))
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x0 x1 x0) x1) (op (op x0 x1) x0)) x1)).trans ((e16 x0 x1 x0 x0) : (op (op (op (d1 x0 x1 x0) x1) (op (op x0 x1) x0)) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 (op x0 x1) x1 (op x0 x1)) x1) (op (op (op x0 x1) x1) (op x0 x1)))).trans ((e17 x1 (op x0 x1) (op x0 x1) x0) : (op (op (d1 (op x0 x1) x1 (op x0 x1)) x1) (op (op (op x0 x1) x1) (op x0 x1))) = x0))
  have e25 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op (op x4 x1) (op (op x3 x1) x3)) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op h x1) (op (op x3 x1) x3)) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e16 h x1 x2 x3)⟩) (d1 (op (op (op x4 x1) (op (op x3 x1) x3)) x1) x1 x2) x4 (e16 (op (op (op x4 x1) (op (op x3 x1) x3)) x1) x1 x2 x3)
  have e26 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) (op (op x2 x1) x2)) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e25 x1 x3 x2 x0) : (d1 (op (op (op x0 x1) (op (op x2 x1) x2)) x1) x1 x3) = x0)
  have e38 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (op x1 (op x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x1 x0 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (op (op x1 (op x0 x2)) x0) x0)).trans ((e21 (op x1 (op x0 x2)) x0) : (d2 (op (op x1 (op x0 x2)) x0) x0) = (op x1 (op x0 x2))))
  have e86 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (d1 x0 x1 x3) x1) (op (op x0 x1) x0)) x1) x1 x2)).trans ((e26 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (op (d1 x0 x1 x3) x1) (op (op x0 x1) x0)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e90 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e26 (d1 x0 x1 x0) x1 x0 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op (d1 x0 x1 x0) x1) (op (op x0 x1) x0)) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e19 x0 x1)) : (d1 (op (op (op (d1 x0 x1 x0) x1) (op (op x0 x1) x0)) x1) x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e20 x0 x1)) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e99 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e86 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e121 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => ((((e38 x1 x0 x2).symm : (op x0 (op x1 x2)) = (d2 (d1 x1 x0 x2) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e86 x1 x0 x3 x2).symm) : (d2 (d1 x1 x0 x2) x1) = (d2 (d1 x1 x0 x3) x1))).trans ((e38 x1 x0 x3) : (d2 (d1 x1 x0 x3) x1) = (op x0 (op x1 x3))))
  have e122 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (op x0 (op x1 x2)) := fun x0 x1 x2 => ((((e38 x1 x0 x1).symm : (op x0 (op x1 x1)) = (d2 (d1 x1 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e90 x1 x0 x2)) : (d2 (d1 x1 x0 x1) x1) = (d2 (d1 x1 x0 x2) x1))).trans ((e38 x1 x0 x2) : (d2 (d1 x1 x0 x2) x1) = (op x0 (op x1 x2))))
  have e133 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op x1 x2)) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((e121 (d2 x0 (op x1 x2)) x1 x2 x3).symm : (op (d2 x0 (op x1 x2)) (op x1 x3)) = (op (d2 x0 (op x1 x2)) (op x1 x2))).trans ((e20 x0 (op x1 x2)) : (op (d2 x0 (op x1 x2)) (op x1 x2)) = x0))
  have e134 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d2 x1 x2) x3)) = (op x0 x1) := fun x0 x1 x2 x3 => (((e121 x0 (d2 x1 x2) x2 x3).symm : (op x0 (op (d2 x1 x2) x3)) = (op x0 (op (d2 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e20 x1 x2)) : (op x0 (op (d2 x1 x2) x2)) = (op x0 x1)))
  have e222 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op (d2 x1 x2) x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d2 x0 (op (d2 x1 x2) x3)) h)) (e20 x1 x2).symm) : (op (d2 x0 (op (d2 x1 x2) x3)) x1) = (op (d2 x0 (op (d2 x1 x2) x3)) (op (d2 x1 x2) x2))).trans ((e133 x0 (d2 x1 x2) x3 x2) : (op (d2 x0 (op (d2 x1 x2) x3)) (op (d2 x1 x2) x2)) = x0))
  have e275 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2) x1) (op x3 x3)) x1) = x0 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op h x1)) (e122 (op (d1 x0 x1 x2) x1) x3 (d2 x3 (op (d2 x1 x0) x0)))) : (op (op (op (d1 x0 x1 x2) x1) (op x3 x3)) x1) = (op (op (op (d1 x0 x1 x2) x1) (op x3 (d2 x3 (op (d2 x1 x0) x0)))) x1)).trans ((congrArg (fun (h : M) => (op (op (op (d1 x0 x1 x2) x1) (op h (d2 x3 (op (d2 x1 x0) x0)))) x1)) (e222 x3 x1 x0 x0).symm) : (op (op (op (d1 x0 x1 x2) x1) (op x3 (d2 x3 (op (d2 x1 x0) x0)))) x1) = (op (op (op (d1 x0 x1 x2) x1) (op (op (d2 x3 (op (d2 x1 x0) x0)) x1) (d2 x3 (op (d2 x1 x0) x0)))) x1))).trans ((e16 x0 x1 x2 (d2 x3 (op (d2 x1 x0) x0))) : (op (op (op (d1 x0 x1 x2) x1) (op (op (d2 x3 (op (d2 x1 x0) x0)) x1) (d2 x3 (op (d2 x1 x0) x0)))) x1) = x0))
  have e2750 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op (op x4 (op x3 x3)) x1) x1 x2) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x3 x3)) x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e275 h x1 x2 x3)⟩) (op (d1 (op (op x4 (op x3 x3)) x1) x1 x2) x1) x4 (e275 (op (op x4 (op x3 x3)) x1) x1 x2 x3)
  obtain ⟨d3, e2751⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e2753 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1) (op x2 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x2 x2)) x1)) (e2751 x0 x1)) : (op (op (d3 x0 x1) (op x2 x2)) x1) = (op (op (op (d1 x0 x1 x0) x1) (op x2 x2)) x1)).trans ((e275 x0 x1 x0 x2) : (op (op (op (d1 x0 x1 x0) x1) (op x2 x2)) x1) = x0))
  have e2754 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x1 x1)) x2) x2) = x0 := fun x0 x1 x2 => (((e2751 (op (op x0 (op x1 x1)) x2) x2) : (d3 (op (op x0 (op x1 x1)) x2) x2) = (op (d1 (op (op x0 (op x1 x1)) x2) x2 (op (op x0 (op x1 x1)) x2)) x2)).trans ((e2750 x2 (op (op x0 (op x1 x1)) x2) x1 x0) : (op (d1 (op (op x0 (op x1 x1)) x2) x2 (op (op x0 (op x1 x1)) x2)) x2) = x0))
  have e2854 : ∀ (x1 x2 x3 : M), (op (d3 (op x3 x1) x1) (op x2 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d3 h x1) (op x2 x2)), (e2753 h x1 x2)⟩) (op (d3 (op x3 x1) x1) (op x2 x2)) x3 (e2753 (op x3 x1) x1 x2)
  have e2855 : ∀ (x0 x1 x2 : M), (op (d3 (op x0 x1) x1) (op x2 x2)) = x0 := fun x0 x1 x2 => ((e2854 x1 x2 x0) : (op (d3 (op x0 x1) x1) (op x2 x2)) = x0)
  have e2857 : ∀ (x0 x1 : M), (d1 x0 (d3 x1 x0) x0) = x1 := fun x0 x1 => (((e9 (d3 x1 x0) x0 x0).symm : (d1 x0 (d3 x1 x0) x0) = (op (op (d3 x1 x0) (op x0 x0)) x0)).trans ((e2753 x1 x0 x0) : (op (op (d3 x1 x0) (op x0 x0)) x0) = x1))
  obtain ⟨d4, e2934⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e2935 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d4 x0 x1) := fun x0 x1 => ((e2934 x0 x1).symm : (op (op x0 (op x0 x0)) x1) = (d4 x0 x1))
  have e2936 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e2934 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x0 (op x0 x0)) x1) x1)).trans ((e2754 x0 x0 x1) : (d3 (op (op x0 (op x0 x0)) x1) x1) = x0))
  have e2953 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op h x2) x2)) (e134 x0 x1 x0 (d2 x1 x0)).symm) : (d3 (op (op x0 x1) x2) x2) = (d3 (op (op x0 (op (d2 x1 x0) (d2 x1 x0))) x2) x2)).trans ((e2754 x0 (d2 x1 x0) x2) : (d3 (op (op x0 (op (d2 x1 x0) (d2 x1 x0))) x2) x2) = x0))
  have e3256 : ∀ (x0 x1 x2 : M), (op (d3 (op x0 x1) x1) x2) = x0 := fun x0 x1 x2 => (((e134 (d3 (op x0 x1) x1) x2 x0 (d2 x2 x0)).symm : (op (d3 (op x0 x1) x1) x2) = (op (d3 (op x0 x1) x1) (op (d2 x2 x0) (d2 x2 x0)))).trans ((e2855 x0 x1 (d2 x2 x0)) : (op (d3 (op x0 x1) x1) (op (d2 x2 x0) (d2 x2 x0))) = x0))
  have e3316 : ∀ (x0 x1 x2 : M), (i1 x0 (d3 x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d3 x0 x1) x2)) (e2857 x1 x0).symm) : (i1 x0 (d3 x0 x1) x2) = (i1 (d1 x1 (d3 x0 x1) x1) (d3 x0 x1) x2)).trans ((e99 x1 (d3 x0 x1) x1 x2) : (i1 (d1 x1 (d3 x0 x1) x1) (d3 x0 x1) x2) = x1))
  have e3469 : ∀ (x0 x1 x2 : M), (i1 (d4 x0 x1) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (d4 x0 x1) h x2)) (e2936 x0 x1).symm) : (i1 (d4 x0 x1) x0 x2) = (i1 (d4 x0 x1) (d3 (d4 x0 x1) x1) x2)).trans ((e3316 (d4 x0 x1) x1 x2) : (i1 (d4 x0 x1) (d3 (d4 x0 x1) x1) x2) = x1))
  have e3624 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e2953 x0 x2 x0).symm) : (op x0 x1) = (op (d3 (op (op x0 x2) x0) x0) x1)).trans ((e3256 (op x0 x2) x0 x1) : (op (d3 (op (op x0 x2) x0) x0) x1) = (op x0 x2)))
  have e3634 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = (d4 x0 x2) := fun x0 x1 x2 => ((((e2935 x0 x1).symm : (d4 x0 x1) = (op (op x0 (op x0 x0)) x1)).trans ((e3624 (op x0 (op x0 x0)) x1 x2) : (op (op x0 (op x0 x0)) x1) = (op (op x0 (op x0 x0)) x2))).trans ((e2935 x0 x2) : (op (op x0 (op x0 x0)) x2) = (d4 x0 x2)))
  have e3651 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e3469 x0 x0 x0).symm : x0 = (i1 (d4 x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e3634 x0 x1 x0).symm) : (i1 (d4 x0 x0) x0 x0) = (i1 (d4 x0 x1) x0 x0))).trans ((e3469 x0 x1 x0) : (i1 (d4 x0 x1) x0 x0) = x1))
  intro ua ub
  exact (e3651 ua ua).symm.trans (e3651 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x0 x2)) x0) x1) (op (op x3 x1) x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

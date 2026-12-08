import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x3)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x3)) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x3)) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x3)) x0) x0) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) (op c910 c900)) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c900) (op c910 c900)) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) (op c910 c900)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c900) (op c910 c900)) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op (op (op c910 c900) (op c910 c900)) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op c900 c911)) = (op (op c901 c910) (op c901 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x3)) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x3)) x0) x0) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) (op x1 x3)) x1) x1) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op h (op x1 x2)) (op x1 x3)) x1) x1)) (s4_6 x1 x0).symm) : (op (op (op (op x0 (op x1 x2)) (op x1 x3)) x1) x1) = (op (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) (op x1 x3)) x1) x1)).trans ((s4_5 x1 (i1 x0 x1) x2 x3) : (op (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) (op x1 x3)) x1) x1) = x3))
    have s4_23 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_10 x0 (op x1 x2) x0 x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op (op x0 (op (op x1 x2) x0)) (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1)).trans ((s4_10 (op (op x0 (op (op x1 x2) x0)) (op (op x1 x2) x0)) x1 x2 x2) : (op (op (op (op (op (op x0 (op (op x1 x2) x0)) (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1) = x2))
    exact (((s4_23 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s4_23 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) (op (i2 x3 x1 x2) x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x0 x2)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x1) (op x0 x2)) x1 x2) x0 (e4 x1 x2 (op (op x0 x1) (op x0 x2)))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x3)) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x3)) x0) x0) = x3)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x0 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 x1) (op x0 x2)) x1 x2) = x0)
  have e13 : ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) (op (i2 x3 x1 x2) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op h x2)), (e10 h x1 x2)⟩) (op (op (i2 x3 x1 x2) x1) (op (i2 x3 x1 x2) x2)) x3 (e10 (i2 x3 x1 x2) x1 x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e14 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (i2 x0 x1 x2) x1) (op (i2 x0 x1 x2) x2))).trans ((e13 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) (op (i2 x0 x1 x2) x2)) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i1 x2 x0)) = (op (op x0 x1) x2) := fun x0 x1 x2 => (((e15 x0 x1 (i1 x2 x0)).symm : (d1 x0 x1 (i1 x2 x0)) = (op (op x0 x1) (op x0 (i1 x2 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e7 x0 x2)) : (op (op x0 x1) (op x0 (i1 x2 x0))) = (op (op x0 x1) x2)))
  have e59 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2) (op x0 x3)) x0) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h (op x0 x3)) x0) x0)) (e15 x0 x1 x2).symm) : (op (op (op (d1 x0 x1 x2) (op x0 x3)) x0) x0) = (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x3)) x0) x0)).trans ((e6 x0 x1 x2 x3) : (op (op (op (op (op x0 x1) (op x0 x2)) (op x0 x3)) x0) x0) = x3))
  have e60 : ∀ (x0 x1 x2 x4 : M), (op (op (d1 x0 x1 x2) (op x0 (op x4 x0))) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (d1 x0 x1 x2) (op x0 h)) x0), (e59 x0 x1 x2 h)⟩) (op (op (d1 x0 x1 x2) (op x0 (op x4 x0))) x0) x4 (e59 x0 x1 x2 (op x4 x0))
  obtain ⟨d2, e61⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x1 x0 x0) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (d1 x1 x0 x0) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e63 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e61 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x1 x0 x0) (op x1 x0)) x1) x1)).trans ((e59 x1 x0 x0 x0) : (op (op (op (d1 x1 x0 x0) (op x1 x0)) x1) x1) = x0))
  have e64 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e61 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 x1 (op x0 x1) (op x0 x1)) (op x1 (op x0 x1))) x1)).trans ((e60 x1 (op x0 x1) (op x0 x1) x0) : (op (op (d1 x1 (op x0 x1) (op x0 x1)) (op x1 (op x0 x1))) x1) = x0))
  have e66 : ∀ (x0 x1 x2 x4 : M), (op (d1 x0 x1 x2) (op x0 (op (op x4 x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (d1 x0 x1 x2) (op x0 h)), (e59 x0 x1 x2 h)⟩) (op (d1 x0 x1 x2) (op x0 (op (op x4 x0) x0))) x4 (e59 x0 x1 x2 (op (op x4 x0) x0))
  obtain ⟨d3, e67⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x1 x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x1 x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e68 : ∀ (x0 x1 : M), (op (d1 x0 x1 x1) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e67 x1 x0).symm : (op (d1 x0 x1 x1) (op x0 x1)) = (d3 x1 x0))
  have e70 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e67 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (d1 x1 (op (op x0 x1) x1) (op (op x0 x1) x1)) (op x1 (op (op x0 x1) x1)))).trans ((e66 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (d1 x1 (op (op x0 x1) x1) (op (op x0 x1) x1)) (op x1 (op (op x0 x1) x1))) = x0))
  have e72 : ∀ (x0 x1 x2 x4 : M), (op x0 (op (op (op (d1 x0 x1 x2) x4) x0) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (d1 x0 x1 x2) h) x0) x0)) (fun (h : M) => ⟨(op x0 h), (e59 x0 x1 x2 h)⟩) (op x0 (op (op (op (d1 x0 x1 x2) x4) x0) x0)) x4 (e59 x0 x1 x2 (op (op (op (d1 x0 x1 x2) x4) x0) x0))
  have e73 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op (d1 x0 x1 x2) x3) x0) x0)) = x3 := fun x0 x1 x2 x3 => ((e72 x0 x1 x2 x3) : (op x0 (op (op (op (d1 x0 x1 x2) x3) x0) x0)) = x3)
  have e129 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e63 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x0 x1) x1) x1) x1)).trans ((e70 (d2 x0 x1) x1) : (d3 (op (op (d2 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e145 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (d3 (i1 x0 x1) x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op h x0) x0)) (e7 x1 x0).symm) : (op (op x0 x0) x0) = (op (op (op x1 (i1 x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e23 x1 (i1 x0 x1) x0).symm) : (op (op (op x1 (i1 x0 x1)) x0) x0) = (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) h)) (e7 x1 x0).symm) : (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) x0) = (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) (op x1 (i1 x0 x1))))).trans ((e68 x1 (i1 x0 x1)) : (op (d1 x1 (i1 x0 x1) (i1 x0 x1)) (op x1 (i1 x0 x1))) = (d3 (i1 x0 x1) x1)))
  have e286 : ∀ (x0 x1 : M), (d3 (d3 (i1 x0 x1) x1) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x0)) (e145 x0 x1).symm) : (d3 (d3 (i1 x0 x1) x1) x0) = (d3 (op (op x0 x0) x0) x0)).trans ((e129 (op x0 x0) x0) : (d3 (op (op x0 x0) x0) x0) = (d2 (op x0 x0) x0))).trans ((e64 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e291 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) (op x1 x0)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d3 h x1) (op x1 x0))) (e8 x1 x0).symm) : (d3 (d3 x0 x1) (op x1 x0)) = (d3 (d3 (i1 (op x1 x0) x1) x1) (op x1 x0))).trans ((e286 (op x1 x0) x1) : (d3 (d3 (i1 (op x1 x0) x1) x1) (op x1 x0)) = (op x1 x0)))
  have e402 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 x0 x1 x2) x3) = x3 := fun x0 x1 x2 x3 => (((((((e129 (d1 x0 x1 x2) x3).symm : (d2 (d1 x0 x1 x2) x3) = (d3 (op (d1 x0 x1 x2) x3) x3)).trans ((congrArg (fun (h : M) => (d3 h x3)) (e64 (op (d1 x0 x1 x2) x3) x0).symm) : (d3 (op (d1 x0 x1 x2) x3) x3) = (d3 (d2 (op (op (d1 x0 x1 x2) x3) x0) x0) x3))).trans ((congrArg (fun (h : M) => (d3 h x3)) (e129 (op (op (d1 x0 x1 x2) x3) x0) x0).symm) : (d3 (d2 (op (op (d1 x0 x1 x2) x3) x0) x0) x3) = (d3 (d3 (op (op (op (d1 x0 x1 x2) x3) x0) x0) x0) x3))).trans ((congrArg (fun (h : M) => (d3 (d3 (op (op (op (d1 x0 x1 x2) x3) x0) x0) x0) h)) (e73 x0 x1 x2 x3).symm) : (d3 (d3 (op (op (op (d1 x0 x1 x2) x3) x0) x0) x0) x3) = (d3 (d3 (op (op (op (d1 x0 x1 x2) x3) x0) x0) x0) (op x0 (op (op (op (d1 x0 x1 x2) x3) x0) x0))))).trans ((e291 (op (op (op (d1 x0 x1 x2) x3) x0) x0) x0) : (d3 (d3 (op (op (op (d1 x0 x1 x2) x3) x0) x0) x0) (op x0 (op (op (op (d1 x0 x1 x2) x3) x0) x0))) = (op x0 (op (op (op (d1 x0 x1 x2) x3) x0) x0)))).trans ((e73 x0 x1 x2 x3) : (op x0 (op (op (op (d1 x0 x1 x2) x3) x0) x0)) = x3))
  have e412 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e17 x0 x0 x0).symm) : (d2 x0 x1) = (d2 (d1 (i2 x0 x0 x0) x0 x0) x1)).trans ((e402 (i2 x0 x0 x0) x0 x0 x1) : (d2 (d1 (i2 x0 x0 x0) x0 x0) x1) = x1))
  have e423 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e412 x1 x0).symm) : (op x0 x0) = (op (d2 x1 x0) x0)).trans ((e63 x1 x0) : (op (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e423 ua ua).symm.trans (e423 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x3)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

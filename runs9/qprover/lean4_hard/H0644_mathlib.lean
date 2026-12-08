import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x0 x3))) x1) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x0 x3))) x1) (op x1 x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x3))) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x1 (op x2 x3))) x0) (op x0 x2)) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 x2)) (op x0 x0))) (s2_3 x2 x0 x1 x0).symm) : (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = (op (op (op (op x0 (op (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) (op x2 x2))) x0) (op x0 x2)) (op x0 x0))).trans ((s2_3 x0 (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) x2 x2) : (op (op (op (op x0 (op (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) (op x2 x2))) x0) (op x0 x2)) (op x0 x0)) = x2))
    have s2_8 : c900 = c901 := ((((s2_6 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) c910) (op c910 c900)) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) c910) h) (op c910 c910))) s2_4) : (op (op (op (op c910 c900) c910) (op c910 c900)) (op c910 c910)) = (op (op (op (op c910 c900) c910) (op c910 c901)) (op c910 c910)))).trans ((s2_6 c910 c900 c901) : (op (op (op (op c910 c900) c910) (op c910 c901)) (op c910 c910)) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x3))) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x1 (op x2 x3))) x0) (op x0 x2)) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 x2)) (op x0 x0))) (s4_5 x2 x0 x1 x0).symm) : (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = (op (op (op (op x0 (op (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) (op x2 x2))) x0) (op x0 x2)) (op x0 x0))).trans ((s4_5 x0 (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) x2 x2) : (op (op (op (op x0 (op (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) (op x2 x2))) x0) (op x0 x2)) (op x0 x0)) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x1 x2)) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 x1) (op x1 x2)) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) (op x1 x1))).trans ((s4_15 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) (op x1 x1)) = x2))
    have s4_24 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x1 x1)) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op x1 x1))) (s4_6 x1 x2).symm) : (op (op (op x0 x1) x2) (op x1 x1)) = (op (op (op x0 x1) (op x1 (i1 x2 x1))) (op x1 x1))).trans ((s4_17 x0 x1 (i1 x2 x1)) : (op (op (op x0 x1) (op x1 (i1 x2 x1))) (op x1 x1)) = (i1 x2 x1)))
    have s4_32 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_24 c900 c910 c900).symm : (i1 c900 c910) = (op (op (op c900 c910) c900) (op c910 c910))).trans ((congrArg (fun (h : M) => (op h (op c910 c910))) s4_8) : (op (op (op c900 c910) c900) (op c910 c910)) = (op (op (op c901 c910) c901) (op c910 c910)))).trans ((s4_24 c901 c910 c901) : (op (op (op c901 c910) c901) (op c910 c910)) = (i1 c901 c910)))
    have s4_36 : c900 = c901 := ((((s4_6 c910 c900).symm : c900 = (op c910 (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_32) : (op c910 (i1 c900 c910)) = (op c910 (i1 c901 c910)))).trans ((s4_6 c910 c901) : (op c910 (i1 c901 c910)) = c901))
    exact (s4_36 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x3))) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x1 (op x2 x3))) x0) (op x0 x2)) (op x0 x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e18 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 (op x1 (op (op x4 (op x0 x0)) x3))) x0) (op x0 (op x4 (op x0 x0)))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x1 (op h x3))) x0) (op x0 h)), (e6 x0 x1 h x3)⟩) (op (op (op x0 (op x1 (op (op x4 (op x0 x0)) x3))) x0) (op x0 (op x4 (op x0 x0)))) x4 (e6 x0 x1 (op x4 (op x0 x0)) x3)
  obtain ⟨d1, e19⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 (op x0 x0))) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 (op x0 (op x0 x0))) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e19 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x0 (op x0 x0))) x1) (op x1 x0)) (op x1 x1))).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 x0))) x1) (op x1 x0)) (op x1 x1)) = x0))
  have e22 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e19 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))) x1) (op x1 (op x0 (op x1 x1))))).trans ((e18 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))) x1) (op x1 (op x0 (op x1 x1)))) = x0))
  have e32 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x0 x2)) (op x0 x0))) (e6 x2 x0 x1 x0).symm) : (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = (op (op (op (op x0 (op (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) (op x2 x2))) x0) (op x0 x2)) (op x0 x0))).trans ((e6 x0 (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) x2 x2) : (op (op (op (op x0 (op (op (op (op x2 (op x0 (op x1 x0))) x2) (op x2 x1)) (op x2 x2))) x0) (op x0 x2)) (op x0 x0)) = x2))
  have e35 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e8 (d1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e21 x1 x0)) : (i1 (op (d1 x1 x0) (op x0 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e54 : ∀ (x0 x1 x2 : M), (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e35 x2 x1).symm) : (d1 (op x0 (i1 x1 (d1 x1 x2))) x2) = (d1 (op x0 (op x2 x2)) x2)).trans ((e22 x0 x2) : (d1 (op x0 (op x2 x2)) x2) = x0))
  obtain ⟨d2, e79⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i1 x0 (d1 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d1 x0 x1))), fun x0 x1 => rfl⟩
  have e81 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e79 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (i1 x0 (d1 x0 x1))) x1)).trans ((e54 x0 x0 x1) : (d1 (op x0 (i1 x0 (d1 x0 x1))) x1) = x0))
  have e86 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e81 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0 x1) x1) (op x1 x1))).trans ((e21 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e104 : ∀ (x0 x1 : M), (i2 (d2 (op (op x0 x0) x1) x0) x1) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e86 (op (op x0 x0) x1) x0).symm) : (i2 (d2 (op (op x0 x0) x1) x0) x1) = (i2 (op (op (op x0 x0) x1) (op x0 x0)) x1)).trans ((e10 (op x0 x0) x1) : (i2 (op (op (op x0 x0) x1) (op x0 x0)) x1) = (op x0 x0)))
  have e208 : ∀ (x0 x1 x2 : M), (d2 (op (op (op x0 x1) x0) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((e86 (op (op (op x0 x1) x0) (op x0 x2)) x0).symm : (d2 (op (op (op x0 x1) x0) (op x0 x2)) x0) = (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0))).trans ((e32 x0 x1 x2) : (op (op (op (op x0 x1) x0) (op x0 x2)) (op x0 x0)) = x2))
  have e209 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (op x0 (d2 x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op x0 h)), (e208 x0 x1 h)⟩) (op (op (op x0 x1) x0) (op x0 (d2 x3 x0))) x3 (e208 x0 x1 (d2 x3 x0))
  have e214 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x0 (d2 x2 x0))) = x2 := fun x0 x1 x2 => ((e209 x0 x1 x2) : (op (op (op x0 x1) x0) (op x0 (d2 x2 x0))) = x2)
  have e217 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op (op h x1) (op x1 x2)) x1)) (e7 x1 x0).symm) : (d2 (op (op x0 x1) (op x1 x2)) x1) = (d2 (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) x1)).trans ((e208 x1 (i1 x0 x1) x2) : (d2 (op (op (op x1 (i1 x0 x1)) x1) (op x1 x2)) x1) = x2))
  have e280 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (i2 x1 x0) := fun x0 x1 => (((e10 (op x0 (d2 x1 x0)) x0).symm : (op x0 (d2 x1 x0)) = (i2 (op (op (op x0 (d2 x1 x0)) x0) (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e214 x0 (d2 x1 x0) x1)) : (i2 (op (op (op x0 (d2 x1 x0)) x0) (op x0 (d2 x1 x0))) x0) = (i2 x1 x0)))
  have e353 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op x1 (d2 x3 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op (op x0 x1) (op x1 h)), (e217 x0 x1 h)⟩) (op (op x0 x1) (op x1 (d2 x3 x1))) x3 (e217 x0 x1 (d2 x3 x1))
  have e354 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i2 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e280 x1 x2).symm) : (op (op x0 x1) (i2 x2 x1)) = (op (op x0 x1) (op x1 (d2 x2 x1)))).trans ((e353 x0 x1 x2) : (op (op x0 x1) (op x1 (d2 x2 x1))) = x2))
  have e365 : ∀ (x0 x1 : M), (op x0 x0) = (i2 x1 (op x0 x1)) := fun x0 x1 => (((e104 x0 (op x0 x1)).symm : (op x0 x0) = (i2 (d2 (op (op x0 x0) (op x0 x1)) x0) (op x0 x1))).trans ((congrArg (fun (h : M) => (i2 h (op x0 x1))) (e217 x0 x0 x1)) : (i2 (d2 (op (op x0 x0) (op x0 x1)) x0) (op x0 x1)) = (i2 x1 (op x0 x1))))
  have e451 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => ((((e86 (op x0 (op x1 x2)) x1).symm : (d2 (op x0 (op x1 x2)) x1) = (op (op x0 (op x1 x2)) (op x1 x1))).trans ((congrArg (fun (h : M) => (op (op x0 (op x1 x2)) h)) (e365 x1 x2)) : (op (op x0 (op x1 x2)) (op x1 x1)) = (op (op x0 (op x1 x2)) (i2 x2 (op x1 x2))))).trans ((e354 x0 (op x1 x2) x2) : (op (op x0 (op x1 x2)) (i2 x2 (op x1 x2))) = x2))
  have e570 : ∀ (x0 x1 x3 : M), (op x0 (op x1 (d2 x3 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op x0 (op x1 h)), (e451 x0 x1 h)⟩) (op x0 (op x1 (d2 x3 x1))) x3 (e451 x0 x1 (d2 x3 x1))
  have e571 : ∀ (x0 x1 x2 : M), (op x0 (i2 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e280 x2 x1).symm) : (op x0 (i2 x1 x2)) = (op x0 (op x2 (d2 x1 x2)))).trans ((e570 x0 x2 x1) : (op x0 (op x2 (d2 x1 x2))) = x1))
  have e604 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => ((((e86 x0 x1).symm : (d2 x0 x1) = (op x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e365 x1 x2)) : (op x0 (op x1 x1)) = (op x0 (i2 x2 (op x1 x2))))).trans ((e571 x0 x2 (op x1 x2)) : (op x0 (i2 x2 (op x1 x2))) = x2))
  intro ua ub
  exact (e604 ua ua ua).symm.trans (e604 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 (op x0 x3))) x1) (op x1 x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

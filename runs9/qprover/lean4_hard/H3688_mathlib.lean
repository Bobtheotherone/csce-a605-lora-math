import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x1 x1) (op (op x0 x1) (op (op x0 x2) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x1 x1) (op (op x0 x1) (op (op x0 x2) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : ∀ (x0 : M), (op (op c910 c910) (op (op c910 c910) (op (op c901 c910) (op (op c900 x0) c910)))) = c900 := fun x0 => (((congrArg (fun (h : M) => (op (op c910 c910) (op (op c910 c910) (op h (op (op c900 x0) c910))))) s2_4.symm) : (op (op c910 c910) (op (op c910 c910) (op (op c901 c910) (op (op c900 x0) c910)))) = (op (op c910 c910) (op (op c910 c910) (op (op c900 c910) (op (op c900 x0) c910))))).trans ((s2_3 c910 c900 x0) : (op (op c910 c910) (op (op c910 c910) (op (op c900 c910) (op (op c900 x0) c910)))) = c900))
    have s2_8 : c900 = c901 := ((((s2_5 c910).symm : c900 = (op (op c910 c910) (op (op c910 c910) (op (op c901 c910) (op (op c900 c910) c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op (op c910 c910) (op (op c901 c910) (op h c910))))) s2_4) : (op (op c910 c910) (op (op c910 c910) (op (op c901 c910) (op (op c900 c910) c910)))) = (op (op c910 c910) (op (op c910 c910) (op (op c901 c910) (op (op c901 c910) c910)))))).trans ((s2_3 c910 c901 c910) : (op (op c910 c910) (op (op c910 c910) (op (op c901 c910) (op (op c901 c910) c910)))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) (op x2 x0)))) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) (op h x0))))) (s4_5 x1 x2 x0).symm) : (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) (op x2 x0)))) = (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x1 x1) (op (op x1 x1) (op (op x2 x1) (op (op x2 x0) x1)))) x0))))).trans ((s4_5 x0 (op x1 x1) (op (op x1 x1) (op (op x2 x1) (op (op x2 x0) x1)))) : (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) (op (op (op x1 x1) (op (op x1 x1) (op (op x2 x1) (op (op x2 x0) x1)))) x0)))) = (op x1 x1)))
    have s4_57 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) x2))) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) h)))) (s4_6 x2 x0).symm) : (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) x2))) = (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) (op (i1 x2 x0) x0))))).trans ((s4_14 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op (op x0 x0) (op (op (op x1 x1) x0) (op (i1 x2 x0) x0)))) = (op x1 x1)))
    have s4_64 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x0)) x1) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op x0 x0)) h)) (s4_5 (op x0 x0) x1 x0).symm) : (op (op (op x0 x0) (op x0 x0)) x1) = (op (op (op x0 x0) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x0 x0)) (op (op x1 x0) (op x0 x0))))))).trans ((s4_57 (op x0 x0) x0 (op (op x1 (op x0 x0)) (op (op x1 x0) (op x0 x0)))) : (op (op (op x0 x0) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x0 x0)) (op (op x1 x0) (op x0 x0)))))) = (op x0 x0)))
    have s4_79 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((s4_64 x0 (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x0 x0)) (op (op x1 x0) (op x0 x0))))).symm : (op x0 x0) = (op (op (op x0 x0) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x0 x0)) (op (op x1 x0) (op x0 x0)))))).trans ((s4_5 (op x0 x0) x1 x0) : (op (op (op x0 x0) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x0 x0)) (op (op x1 x0) (op x0 x0))))) = x1))
    exact (((s4_79 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_79 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op (op c900 c911) c910)) = (op (op c901 c910) (op (op c901 c911) c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_20 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op h x0))))) (s6_10 x1 x2).symm) : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 (i2 x2 x1)) x0))))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 (i2 x2 x1)) x0)))) = x1))
    have s6_24 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) h)))) (s6_8 x2 x0).symm) : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) x2))) = (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s6_20 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s6_31 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) h))) (s6_10 (op x2 x0) x1).symm) : (op (op x0 x0) (op (op x0 x0) x1)) = (op (op x0 x0) (op (op x0 x0) (op (op x2 x0) (i2 x1 (op x2 x0)))))).trans ((s6_24 x0 x2 (i2 x1 (op x2 x0))) : (op (op x0 x0) (op (op x0 x0) (op (op x2 x0) (i2 x1 (op x2 x0))))) = x2))
    exact (((s6_31 c900 c900 c900).symm : c900 = (op (op c900 c900) (op (op c900 c900) c900))).trans ((s6_31 c900 c900 c901) : (op (op c900 c900) (op (op c900 c900) c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x1) (op (op (i3 x3 x1 x2) x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op (op x0 x2) x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op (op x0 x2) x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) x0 (e6 x1 x2 (op (op x0 x1) (op (op x0 x2) x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) = x0 := fun x0 x1 x2 => ((e7 x0 x1 x2) : (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) = x0)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x0 x2) x1)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x0 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x2) x1)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op (op x0 x1) (op (op x0 x2) x1)) = (d1 x0 x1 x2))
  have e26 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1 x2)) (e24 x0 x1 x2)) : (i3 (d1 x0 x1 x2) x1 x2) = (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2)).trans ((e14 x0 x1 x2) : (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) = x0))
  have e32 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 x1)) x1 (i2 x2 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) (op h x1)) x1 (i2 x2 x0))) (e11 x0 x2).symm) : (i3 (op (op x0 x1) (op x2 x1)) x1 (i2 x2 x0)) = (i3 (op (op x0 x1) (op (op x0 (i2 x2 x0)) x1)) x1 (i2 x2 x0))).trans ((e14 x0 x1 (i2 x2 x0)) : (i3 (op (op x0 x1) (op (op x0 (i2 x2 x0)) x1)) x1 (i2 x2 x0)) = x0))
  have e46 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x2) x1 (i2 (i1 x2 x1) x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) h) x1 (i2 (i1 x2 x1) x0))) (e9 x2 x1).symm) : (i3 (op (op x0 x1) x2) x1 (i2 (i1 x2 x1) x0)) = (i3 (op (op x0 x1) (op (i1 x2 x1) x1)) x1 (i2 (i1 x2 x1) x0))).trans ((e32 x0 x1 (i1 x2 x1)) : (i3 (op (op x0 x1) (op (i1 x2 x1) x1)) x1 (i2 (i1 x2 x1) x0)) = x0))
  have e79 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2))) (e11 (op x2 x1) x0).symm) : (i3 x0 x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2)) = (i3 (op (op x2 x1) (i2 x0 (op x2 x1))) x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2))).trans ((e46 x2 x1 (i2 x0 (op x2 x1))) : (i3 (op (op x2 x1) (i2 x0 (op x2 x1))) x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2)) = x2))
  have e1389 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) h))) (e25 x1 x0 x2).symm) : (op (op x0 x0) (op (op x0 x0) (d1 x1 x0 x2))) = (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0))))).trans ((e8 x0 x1 x2) : (op (op x0 x0) (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1))
  have e1396 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x0) (op (op x0 x0) x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op (op x0 x0) h))) (fun (h : M) => ⟨(d1 h x0 x2), (e1389 x0 h x2)⟩) (d1 (op (op x0 x0) (op (op x0 x0) x3)) x0 x2) x3 (e1389 x0 (op (op x0 x0) (op (op x0 x0) x3)) x2)
  have e1397 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x0) (op (op x0 x0) x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e1396 x0 x2 x1) : (d1 (op (op x0 x0) (op (op x0 x0) x1)) x0 x2) = x1)
  have e1780 : ∀ (x0 x1 : M), (d1 (d1 x0 x0 x0) x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0 x1)) (e25 x0 x0 x0).symm) : (d1 (d1 x0 x0 x0) x0 x1) = (d1 (op (op x0 x0) (op (op x0 x0) x0)) x0 x1)).trans ((e1397 x0 x0 x1) : (d1 (op (op x0 x0) (op (op x0 x0) x0)) x0 x1) = x0))
  have e1823 : ∀ (x0 x1 : M), (d1 x0 x0 x0) = (i3 x0 x0 x1) := fun x0 x1 => (((e26 (d1 x0 x0 x0) x0 x1).symm : (d1 x0 x0 x0) = (i3 (d1 (d1 x0 x0 x0) x0 x1) x0 x1)).trans ((congrArg (fun (h : M) => (i3 h x0 x1)) (e1780 x0 x1)) : (i3 (d1 (d1 x0 x0 x0) x0 x1) x0 x1) = (i3 x0 x0 x1)))
  have e1936 : ∀ (x0 x1 : M), (d1 x0 x0 x0) = x1 := fun x0 x1 => (((e1823 x0 (i2 (i1 (i2 x0 (op x1 x0)) x0) x1)) : (d1 x0 x0 x0) = (i3 x0 x0 (i2 (i1 (i2 x0 (op x1 x0)) x0) x1))).trans ((e79 x0 x0 x1) : (i3 x0 x0 (i2 (i1 (i2 x0 (op x1 x0)) x0) x1)) = x1))
  intro ua ub
  exact (e1936 ua ua).symm.trans (e1936 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x1 x1) (op (op x0 x1) (op (op x0 x2) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

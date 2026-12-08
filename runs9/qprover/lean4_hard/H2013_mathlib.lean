import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x1 (op x1 x2)) (op x1 (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x1 (op x1 x2)) (op x1 (op x0 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 (op x0 x2)) (op x0 (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x0 (op x0 x2)) (op x0 (op x1 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c910 (op c910 c900)) (op c910 (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c910 (op c910 c900)) (op c910 (op c900 c910)))))) s2_4) : (op c910 (op (op c900 c910) (op (op c910 (op c910 c900)) (op c910 (op c900 c910))))) = (op c910 (op (op c901 c910) (op (op c910 (op c910 c900)) (op c910 (op c900 c910))))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c901 c910) (op (op c910 (op c910 c900)) (op c910 h))))) s2_4) : (op c910 (op (op c901 c910) (op (op c910 (op c910 c900)) (op c910 (op c900 c910))))) = (op c910 (op (op c901 c910) (op (op c910 (op c910 c900)) (op c910 (op c901 c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op c910 (op c910 c900)) (op c910 (op c901 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 (op x0 x2)) (op x0 (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x0 (op x0 x2)) (op x0 (op x1 x0))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 x2) (op x0 (op x1 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x0 h) (op x0 (op x1 x0)))))) (s4_5 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x0 x2) (op x0 (op x1 x0))))) = (op x0 (op (op x1 x0) (op (op x0 (op x0 (op (op x2 x0) (op (op x0 (op x0 x0)) (op x0 (op x2 x0)))))) (op x0 (op x1 x0)))))).trans ((s4_5 x0 x1 (op (op x2 x0) (op (op x0 (op x0 x0)) (op x0 (op x2 x0))))) : (op x0 (op (op x1 x0) (op (op x0 (op x0 (op (op x2 x0) (op (op x0 (op x0 x0)) (op x0 (op x2 x0)))))) (op x0 (op x1 x0))))) = x1))
    have s4_53 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 (op x1 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 (op x1 x0)))))) (s4_14 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 (op x1 x0))))) = (op x0 (op (op x1 x0) (op (op x0 (op (op x2 x0) (op (op x0 x0) (op x0 (op x2 x0))))) (op x0 (op x1 x0)))))).trans ((s4_14 x0 x1 (op (op x2 x0) (op (op x0 x0) (op x0 (op x2 x0))))) : (op x0 (op (op x1 x0) (op (op x0 (op (op x2 x0) (op (op x0 x0) (op x0 (op x2 x0))))) (op x0 (op x1 x0))))) = x1))
    have s4_70 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 (op x0 (op x1 x0))).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 (op x1 x0))) (op x0 (op x1 x0)))))).trans ((s4_53 x0 x1 (i1 x2 (op x0 (op x1 x0)))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 (op x1 x0))) (op x0 (op x1 x0))))) = x1))
    have s4_91 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_70 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_70 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_91 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_91 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 (op x0 x2)) (op x0 (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x0 (op x0 x2)) (op x0 (op x1 x0))))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_17 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 x1)))) = (i1 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 h))))) (s6_8 x1 x0).symm) : (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 x1)))) = (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0)))))) (s6_8 x1 x0).symm) : (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0))))) = (op x0 (op (op (i1 x1 x0) x0) (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0))))))).trans ((s6_7 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) x0) (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0))))) = (i1 x1 x0)))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x0 x2) (op x0 x1)))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op (op x0 h) (op x0 x1))))) (s6_10 x0 x2).symm) : (op x0 (op x1 (op (op x0 x2) (op x0 x1)))) = (op x0 (op x1 (op (op x0 (op x0 (i2 x2 x0))) (op x0 x1))))).trans ((s6_17 x0 x1 (i2 x2 x0)) : (op x0 (op x1 (op (op x0 (op x0 (i2 x2 x0))) (op x0 x1)))) = (i1 x1 x0)))
    have s6_41 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 (op x0 x1)))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op h (op x0 x1))))) (s6_10 x0 x2).symm) : (op x0 (op x1 (op x2 (op x0 x1)))) = (op x0 (op x1 (op (op x0 (i2 x2 x0)) (op x0 x1))))).trans ((s6_29 x0 x1 (i2 x2 x0)) : (op x0 (op x1 (op (op x0 (i2 x2 x0)) (op x0 x1)))) = (i1 x1 x0)))
    have s6_48 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (s6_8 x2 (op x0 x1)).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op (i1 x2 (op x0 x1)) (op x0 x1))))).trans ((s6_41 x0 x1 (i1 x2 (op x0 x1))) : (op x0 (op x1 (op (i1 x2 (op x0 x1)) (op x0 x1)))) = (i1 x1 x0)))
    have s6_60 : ∀ (x0 x1 x2 : M), (op x0 x1) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 x2 x1).symm) : (op x0 x1) = (op x0 (op x2 (i2 x1 x2)))).trans ((s6_48 x0 x2 (i2 x1 x2)) : (op x0 (op x2 (i2 x1 x2))) = (i1 x2 x0)))
    have s6_64 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x0)) (s6_60 x0 x1 x2)) : (op (op x0 x1) x0) = (op (i1 x2 x0) x0)).trans ((s6_8 x2 x0) : (op (i1 x2 x0) x0) = x2))
    exact (((s6_64 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s6_64 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op (i3 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x0 x1)) x1) x0 (e6 x1 (op x0 (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 (op x0 x2)) (op x0 (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x0 (op x0 x2)) (op x0 (op x1 x0))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x0 x1)) x1) = x0)
  have e24 : ∀ (x0 x1 : M), (i3 (op (i1 x0 x1) x0) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op (i1 x0 x1) h) x1)) (e9 x0 x1).symm) : (i3 (op (i1 x0 x1) x0) x1) = (i3 (op (i1 x0 x1) (op (i1 x0 x1) x1)) x1)).trans ((e14 (i1 x0 x1) x1) : (i3 (op (i1 x0 x1) (op (i1 x0 x1) x1)) x1) = (i1 x0 x1)))
  have e25 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i2 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) (i2 x1 x0))) (e11 x0 x1).symm) : (i3 (op x0 x1) (i2 x1 x0)) = (i3 (op x0 (op x0 (i2 x1 x0))) (i2 x1 x0))).trans ((e14 x0 (i2 x1 x0)) : (i3 (op x0 (op x0 (i2 x1 x0))) (i2 x1 x0)) = x0))
  have e27 : ∀ (x0 x1 : M), (i3 x0 (i2 (i2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i2 (i2 x0 x1) x1))) (e11 x1 x0).symm) : (i3 x0 (i2 (i2 x0 x1) x1)) = (i3 (op x1 (i2 x0 x1)) (i2 (i2 x0 x1) x1))).trans ((e25 x1 (i2 x0 x1)) : (i3 (op x1 (i2 x0 x1)) (i2 (i2 x0 x1) x1)) = x1))
  have e35 : ∀ (x0 : M), (i1 x0 x0) = (i3 x0 x0) := fun x0 => (((e24 x0 x0).symm : (i1 x0 x0) = (i3 (op (i1 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (e9 x0 x0)) : (i3 (op (i1 x0 x0) x0) x0) = (i3 x0 x0)))
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op x1 (op x1 x0)) (op x1 (op x0 x1)))) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x1 (op x1 x0)) (op x1 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x0) (op (op x0 (op x0 x1)) (op x0 (op x1 x0)))))).trans ((e8 x0 x1 x1) : (op x0 (op (op x1 x0) (op (op x0 (op x0 x1)) (op x0 (op x1 x0))))) = x1))
  have e46 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 x1)))) = (i1 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 h))))) (e9 x1 x0).symm) : (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 x1)))) = (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0)))))) (e9 x1 x0).symm) : (op x0 (op x1 (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0))))) = (op x0 (op (op (i1 x1 x0) x0) (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0))))))).trans ((e8 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) x0) (op (op x0 (op x0 x2)) (op x0 (op (i1 x1 x0) x0))))) = (i1 x1 x0)))
  have e63 : ∀ (x0 x1 : M), (i2 x0 x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e43 x1 x0).symm) : (i2 x0 x1) = (i2 (op x1 (d1 x0 x1)) x1)).trans ((e12 x1 (d1 x0 x1)) : (i2 (op x1 (d1 x0 x1)) x1) = (d1 x0 x1)))
  have e75 : ∀ (x0 x1 : M), (i3 x0 (d1 (d1 x0 x1) x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i3 x0 h)) (e63 (d1 x0 x1) x1).symm) : (i3 x0 (d1 (d1 x0 x1) x1)) = (i3 x0 (i2 (d1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i3 x0 (i2 h x1))) (e63 x0 x1).symm) : (i3 x0 (i2 (d1 x0 x1) x1)) = (i3 x0 (i2 (i2 x0 x1) x1)))).trans ((e27 x0 x1) : (i3 x0 (i2 (i2 x0 x1) x1)) = x1))
  have e122 : ∀ (x0 x1 : M), (i3 (i3 x0 x0) (op (op x0 (op x0 x1)) (op x0 x0))) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i3 h (op (op x0 (op x0 x1)) (op x0 x0)))) (e35 x0).symm) : (i3 (i3 x0 x0) (op (op x0 (op x0 x1)) (op x0 x0))) = (i3 (i1 x0 x0) (op (op x0 (op x0 x1)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i3 h (op (op x0 (op x0 x1)) (op x0 x0)))) (e46 x0 x0 x1).symm) : (i3 (i1 x0 x0) (op (op x0 (op x0 x1)) (op x0 x0))) = (i3 (op x0 (op x0 (op (op x0 (op x0 x1)) (op x0 x0)))) (op (op x0 (op x0 x1)) (op x0 x0))))).trans ((e14 x0 (op (op x0 (op x0 x1)) (op x0 x0))) : (i3 (op x0 (op x0 (op (op x0 (op x0 x1)) (op x0 x0)))) (op (op x0 (op x0 x1)) (op x0 x0))) = x0))
  have e149 : ∀ (x0 x1 : M), (i3 (i3 x0 x0) (op (op x0 x1) (op x0 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i3 x0 x0) (op (op x0 h) (op x0 x0)))) (e43 x0 x1).symm) : (i3 (i3 x0 x0) (op (op x0 x1) (op x0 x0))) = (i3 (i3 x0 x0) (op (op x0 (op x0 (d1 x1 x0))) (op x0 x0)))).trans ((e122 x0 (d1 x1 x0)) : (i3 (i3 x0 x0) (op (op x0 (op x0 (d1 x1 x0))) (op x0 x0))) = x0))
  have e162 : ∀ (x0 x1 : M), (i3 (i3 x0 x0) (op x1 (op x0 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i3 x0 x0) (op h (op x0 x0)))) (e43 x0 x1).symm) : (i3 (i3 x0 x0) (op x1 (op x0 x0))) = (i3 (i3 x0 x0) (op (op x0 (d1 x1 x0)) (op x0 x0)))).trans ((e149 x0 (d1 x1 x0)) : (i3 (i3 x0 x0) (op (op x0 (d1 x1 x0)) (op x0 x0))) = x0))
  have e171 : ∀ (x0 x1 : M), (i3 (i3 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i3 x0 x0) h)) (e9 x1 (op x0 x0)).symm) : (i3 (i3 x0 x0) x1) = (i3 (i3 x0 x0) (op (i1 x1 (op x0 x0)) (op x0 x0)))).trans ((e162 x0 (i1 x1 (op x0 x0))) : (i3 (i3 x0 x0) (op (i1 x1 (op x0 x0)) (op x0 x0))) = x0))
  have e189 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e75 (i3 x1 x1) x0).symm : x0 = (i3 (i3 x1 x1) (d1 (d1 (i3 x1 x1) x0) x0))).trans ((e171 x1 (d1 (d1 (i3 x1 x1) x0) x0)) : (i3 (i3 x1 x1) (d1 (d1 (i3 x1 x1) x0) x0)) = x1))
  intro ua ub
  exact (e189 ua ua).symm.trans (e189 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) x1) (op (op x2 x1) x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) x1) (op (op x2 x1) x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

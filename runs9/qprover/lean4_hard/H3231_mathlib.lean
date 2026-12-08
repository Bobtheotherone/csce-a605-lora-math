import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op x1 (op x2 (op x0 x1))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op x1 (op x2 (op x0 x1)))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c910 (op c910 (op c900 (op c900 c910))))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 (op c910 (op c900 (op c900 c910))))))) s2_4) : (op c910 (op (op c900 c910) (op c910 (op c910 (op c900 (op c900 c910)))))) = (op c910 (op (op c901 c910) (op c910 (op c910 (op c900 (op c900 c910)))))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c901 c910) (op c910 (op c910 (op c900 h)))))) s2_4) : (op c910 (op (op c901 c910) (op c910 (op c910 (op c900 (op c900 c910)))))) = (op c910 (op (op c901 c910) (op c910 (op c910 (op c900 (op c901 c910)))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 c910) (op c910 (op c910 (op c900 (op c901 c910)))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op x0 x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 (op x0 h))))) (s4_6 x2 (op x1 x0)).symm) : (op x0 (op (op x1 x0) (op x0 (op x0 x2)))) = (op x0 (op (op x1 x0) (op x0 (op x0 (op (i1 x2 (op x1 x0)) (op x1 x0))))))).trans ((s4_5 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op (op x1 x0) (op x0 (op x0 (op (i1 x2 (op x1 x0)) (op x1 x0)))))) = x1))
    have s4_19 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (s4_11 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op x0 x2))) = (op x0 (op (op x1 x0) (op x0 (op x0 (op (op x2 x0) (op x0 (op x0 x0)))))))).trans ((s4_11 x0 x1 (op (op x2 x0) (op x0 (op x0 x0)))) : (op x0 (op (op x1 x0) (op x0 (op x0 (op (op x2 x0) (op x0 (op x0 x0))))))) = x1))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_19 x0 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op x0 (op (op x2 x0) (op x0 x0)))))).trans ((s4_19 x0 x1 (op (op x2 x0) (op x0 x0))) : (op x0 (op (op x1 x0) (op x0 (op (op x2 x0) (op x0 x0))))) = x1))
    have s4_29 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_25 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_25 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_29 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_29 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 (op c910 c900))) = (op c901 (op c911 (op c910 c901))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_18 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op x0 x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 (op x0 h))))) (s6_8 x2 (op x1 x0)).symm) : (op x0 (op (op x1 x0) (op x0 (op x0 x2)))) = (op x0 (op (op x1 x0) (op x0 (op x0 (op (i1 x2 (op x1 x0)) (op x1 x0))))))).trans ((s6_7 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op (op x1 x0) (op x0 (op x0 (op (i1 x2 (op x1 x0)) (op x1 x0)))))) = x1))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (s6_10 x0 x2).symm) : (op x0 (op (op x1 x0) (op x0 x2))) = (op x0 (op (op x1 x0) (op x0 (op x0 (i2 x2 x0)))))).trans ((s6_18 x0 x1 (i2 x2 x0)) : (op x0 (op (op x1 x0) (op x0 (op x0 (i2 x2 x0))))) = x1))
    have s6_38 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_10 x0 x2).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op x0 (i2 x2 x0))))).trans ((s6_29 x0 x1 (i2 x2 x0)) : (op x0 (op (op x1 x0) (op x0 (i2 x2 x0)))) = x1))
    have s6_45 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_38 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_45 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_45 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i3 x3 x1 x2) (op x2 (op x1 (i3 x3 x1 x2)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 (op x1 x0)))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 (op x1 x0)))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x2 (op x1 x0))) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op x0 (op x2 (op x1 x0))) x1 x2) x0 (e6 x1 x2 (op x0 (op x2 (op x1 x0))))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 (op x2 x0))) x2 x1) = x0 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (i3 (op x0 (op x1 (op x2 x0))) x2 x1) = x0)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op x1 (op x2 x0))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op x0 (op x1 (op x2 x0))) = (d1 x0 x1 x2))
  have e26 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x2 x1)) (e24 x0 x1 x2)) : (i3 (d1 x0 x1 x2) x2 x1) = (i3 (op x0 (op x1 (op x2 x0))) x2 x1)).trans ((e14 x0 x1 x2) : (i3 (op x0 (op x1 (op x2 x0))) x2 x1) = x0))
  have e33 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 (op x2 x0)) x2) = (op x0 x1) := fun x0 x1 x2 => (((e25 x0 (i1 x1 (op x2 x0)) x2).symm : (d1 x0 (i1 x1 (op x2 x0)) x2) = (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e9 x1 (op x2 x0))) : (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))) = (op x0 x1)))
  have e247 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (d1 x0 x2 x1)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (e25 x0 x2 x1).symm) : (op x0 (op (op x1 x0) (op x0 (d1 x0 x2 x1)))) = (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0))))))).trans ((e8 x0 x1 x2) : (op x0 (op (op x1 x0) (op x0 (op x0 (op x2 (op x1 x0)))))) = x1))
  have e266 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 (op x0 x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (e33 x0 x2 x1).symm) : (op x0 (op (op x1 x0) (op x0 (op x0 x2)))) = (op x0 (op (op x1 x0) (op x0 (d1 x0 (i1 x2 (op x1 x0)) x1))))).trans ((e247 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op (op x1 x0) (op x0 (d1 x0 (i1 x2 (op x1 x0)) x1)))) = x1))
  have e419 : ∀ (x0 x1 : M), (op x0 (d1 (op x1 x0) x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e25 (op x1 x0) x0 x0).symm) : (op x0 (d1 (op x1 x0) x0 x0)) = (op x0 (op (op x1 x0) (op x0 (op x0 (op x1 x0)))))).trans ((e266 x0 x1 (op x1 x0)) : (op x0 (op (op x1 x0) (op x0 (op x0 (op x1 x0))))) = x1))
  have e439 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op x0 h)))) (e247 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op x0 x2))) = (op x0 (op (op x1 x0) (op x0 (op x0 (op (op x2 x0) (op x0 (d1 x0 x0 x2)))))))).trans ((e266 x0 x1 (op (op x2 x0) (op x0 (d1 x0 x0 x2)))) : (op x0 (op (op x1 x0) (op x0 (op x0 (op (op x2 x0) (op x0 (d1 x0 x0 x2))))))) = x1))
  have e487 : ∀ (x0 x2 : M), (d1 (op (op x0 x2) x0) x0 x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 (op h x0) x0 x0), (e419 x0 h)⟩) (d1 (op (op x0 x2) x0) x0 x0) x2 (e419 x0 (op x0 x2))
  have e488 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) x0) x0 x0) = x1 := fun x0 x1 => ((e487 x0 x1) : (d1 (op (op x0 x1) x0) x0 x0) = x1)
  have e491 : ∀ (x0 x1 : M), (i1 x0 (d1 (op x0 x1) x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d1 (op x0 x1) x1 x1))) (e419 x1 x0).symm) : (i1 x0 (d1 (op x0 x1) x1 x1)) = (i1 (op x1 (d1 (op x0 x1) x1 x1)) (d1 (op x0 x1) x1 x1))).trans ((e10 x1 (d1 (op x0 x1) x1 x1)) : (i1 (op x1 (d1 (op x0 x1) x1 x1)) (d1 (op x0 x1) x1 x1)) = x1))
  have e520 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (i3 x1 x0 x0) := fun x0 x1 => (((e26 (op (op x0 x1) x0) x0 x0).symm : (op (op x0 x1) x0) = (i3 (d1 (op (op x0 x1) x0) x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i3 h x0 x0)) (e488 x0 x1)) : (i3 (d1 (op (op x0 x1) x0) x0 x0) x0 x0) = (i3 x1 x0 x0)))
  obtain ⟨d3, e585⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e587 : ∀ (x0 x1 : M), (i1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e585 x1 x0)) : (i1 x0 (d3 x1 x0)) = (i1 x0 (d1 (op x0 x1) x1 x1))).trans ((e491 x0 x1) : (i1 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e602 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e587 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (i1 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e9 x1 (d3 x0 x1)) : (op (i1 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e699 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op x0 x2)), (e439 x0 h x2)⟩) (op (op (op x0 x3) x0) (op x0 x2)) x3 (e439 x0 (op x0 x3) x2)
  have e700 : ∀ (x0 x1 x2 : M), (op (i3 x0 x1 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e520 x1 x0).symm) : (op (i3 x0 x1 x1) (op x1 x2)) = (op (op (op x1 x0) x1) (op x1 x2))).trans ((e699 x1 x2 x0) : (op (op (op x1 x0) x1) (op x1 x2)) = x0))
  have e767 : ∀ (x0 x1 x2 : M), (op (i3 x0 x1 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i3 x0 x1 x1) h)) (e602 x1 x2).symm) : (op (i3 x0 x1 x1) x2) = (op (i3 x0 x1 x1) (op x1 (d3 x1 x2)))).trans ((e700 x0 x1 (d3 x1 x2)) : (op (i3 x0 x1 x1) (op x1 (d3 x1 x2))) = x0))
  have e856 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e602 (i3 x1 x0 x0) x0).symm : x0 = (op (i3 x1 x0 x0) (d3 (i3 x1 x0 x0) x0))).trans ((e767 x1 x0 (d3 (i3 x1 x0 x0) x0)) : (op (i3 x1 x0 x0) (d3 (i3 x1 x0 x0) x0)) = x1))
  intro ua ub
  exact (e856 ua ua).symm.trans (e856 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op x1 (op x1 (op x2 (op x0 x1))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

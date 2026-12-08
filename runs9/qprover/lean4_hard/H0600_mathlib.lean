import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op x0 x0)) (op (op (op x1 (op x1 x3)) x3) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op x0 x0)) (op (op (op x1 (op x1 x3)) x3) x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 (op x0 x3)) x3) x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 (op x0 x3)) x3) x0)) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 c900) (op c900 c900)) (op (op (op c900 (op c900 c900)) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) h) (op (op (op c900 (op c900 c900)) c900) c900))) s2_4) : (op (op (op c900 c900) (op c900 c900)) (op (op (op c900 (op c900 c900)) c900) c900)) = (op (op (op c900 c900) (op c901 c901)) (op (op (op c900 (op c900 c900)) c900) c900)))).trans ((s2_3 c900 c900 c901 c900) : (op (op (op c900 c900) (op c901 c901)) (op (op (op c900 (op c900 c900)) c900) c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 (op x0 x3)) x3) x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 (op x0 x3)) x3) x0)) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_10 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x2) (op (op (op x0 (op x0 x3)) x3) x0)) = (i1 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op (op (op x0 (op x0 x3)) x3) x0))) (s4_6 x2).symm) : (op (op (op x0 x1) x2) (op (op (op x0 (op x0 x3)) x3) x0)) = (op (op (op x0 x1) (op (i1 x2) (i1 x2))) (op (op (op x0 (op x0 x3)) x3) x0))).trans ((s4_5 x0 x1 (i1 x2) x3) : (op (op (op x0 x1) (op (i1 x2) (i1 x2))) (op (op (op x0 (op x0 x3)) x3) x0)) = (i1 x2)))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op (op (i1 x0) (op (i1 x0) x2)) x2) (i1 x0))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op (op (op (i1 x0) (op (i1 x0) x2)) x2) (i1 x0)))) (s4_6 x0).symm) : (op (op x0 x1) (op (op (op (i1 x0) (op (i1 x0) x2)) x2) (i1 x0))) = (op (op (op (i1 x0) (i1 x0)) x1) (op (op (op (i1 x0) (op (i1 x0) x2)) x2) (i1 x0)))).trans ((s4_10 (i1 x0) (i1 x0) x1 x2) : (op (op (op (i1 x0) (i1 x0)) x1) (op (op (op (i1 x0) (op (i1 x0) x2)) x2) (i1 x0))) = (i1 x1)))
    have s4_31 : (i1 c900) = (i1 c901) := ((((s4_16 c910 c900 c900).symm : (i1 c900) = (op (op c910 c900) (op (op (op (i1 c910) (op (i1 c910) c900)) c900) (i1 c910)))).trans ((congrArg (fun (h : M) => (op h (op (op (op (i1 c910) (op (i1 c910) c900)) c900) (i1 c910)))) s4_8) : (op (op c910 c900) (op (op (op (i1 c910) (op (i1 c910) c900)) c900) (i1 c910))) = (op (op c910 c901) (op (op (op (i1 c910) (op (i1 c910) c900)) c900) (i1 c910))))).trans ((s4_16 c910 c901 c900) : (op (op c910 c901) (op (op (op (i1 c910) (op (i1 c910) c900)) c900) (i1 c910))) = (i1 c901)))
    have s4_41 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_31) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_31) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_41 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 (op x0 x3)) x3) x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 (op x0 x3)) x3) x0)) = x2)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_18 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op x2 (op x2 x3)) x3) x2)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) (op (op (op x2 (op x2 x3)) x3) x2))) (s6_10 x2 x0).symm) : (op (op x0 (op x1 x1)) (op (op (op x2 (op x2 x3)) x3) x2)) = (op (op (op x2 (i2 x0 x2)) (op x1 x1)) (op (op (op x2 (op x2 x3)) x3) x2))).trans ((s6_7 x2 (i2 x0 x2) x1 x3) : (op (op (op x2 (i2 x0 x2)) (op x1 x1)) (op (op (op x2 (op x2 x3)) x3) x2)) = x1))
    have s6_35 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) h)) (s6_18 (op (op (op (op x0 (op x0 x0)) x0) x0) (op (op (op (op x0 (op x0 x0)) x0) x0) (op x2 x2))) x2 x0 x0).symm) : (op (op x0 (op x1 x1)) x2) = (op (op x0 (op x1 x1)) (op (op (op (op (op (op x0 (op x0 x0)) x0) x0) (op (op (op (op x0 (op x0 x0)) x0) x0) (op x2 x2))) (op x2 x2)) (op (op (op x0 (op x0 x0)) x0) x0)))).trans ((s6_18 x0 x1 (op (op (op x0 (op x0 x0)) x0) x0) (op x2 x2)) : (op (op x0 (op x1 x1)) (op (op (op (op (op (op x0 (op x0 x0)) x0) x0) (op (op (op (op x0 (op x0 x0)) x0) x0) (op x2 x2))) (op x2 x2)) (op (op (op x0 (op x0 x0)) x0) x0))) = x1))
    have s6_41 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s6_10 (op x0 (op x1 x1)) x0).symm : x0 = (op (op x0 (op x1 x1)) (i2 x0 (op x0 (op x1 x1))))).trans ((s6_35 x0 x1 (i2 x0 (op x0 (op x1 x1)))) : (op (op x0 (op x1 x1)) (i2 x0 (op x0 (op x1 x1)))) = x1))
    exact (((s6_41 c900 c900).symm : c900 = c900).trans ((s6_41 c900 c901) : c900 = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op (i3 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x0 x1)) x1) x0 (e6 x1 (op x0 (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 (op x0 x3)) x3) x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 (op x0 x3)) x3) x0)) = x2)
  have e9 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x0 x1)) x1) = x0)
  have e21 : ∀ (x0 x1 : M), (i3 (op x0 x1) (i2 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) (i2 x1 x0))) (e11 x0 x1).symm) : (i3 (op x0 x1) (i2 x1 x0)) = (i3 (op x0 (op x0 (i2 x1 x0))) (i2 x1 x0))).trans ((e14 x0 (i2 x1 x0)) : (i3 (op x0 (op x0 (i2 x1 x0))) (i2 x1 x0)) = x0))
  have e23 : ∀ (x0 x1 : M), (i3 x0 (i2 (i2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i2 (i2 x0 x1) x1))) (e11 x1 x0).symm) : (i3 x0 (i2 (i2 x0 x1) x1)) = (i3 (op x1 (i2 x0 x1)) (i2 (i2 x0 x1) x1))).trans ((e21 x1 (i2 x0 x1)) : (i3 (op x1 (i2 x0 x1)) (i2 (i2 x0 x1) x1)) = x1))
  have e24 : ∀ (x0 x2 : M), (i2 (i2 x0 (i3 x0 x2)) (i3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 x0 h)) (fun (h : M) => ⟨(i2 (i2 x0 h) h), (e23 x0 h)⟩) (i2 (i2 x0 (i3 x0 x2)) (i3 x0 x2)) x2 (e23 x0 (i3 x0 x2))
  have e25 : ∀ (x0 x1 : M), (i2 (i2 x0 (i3 x0 x1)) (i3 x0 x1)) = x1 := fun x0 x1 => ((e24 x0 x1) : (i2 (i2 x0 (i3 x0 x1)) (i3 x0 x1)) = x1)
  have e39 : ∀ (x0 x1 : M), (op (op x0 (op x0 (op x1 x1))) (op x1 x1)) = (i3 x1 x0) := fun x0 x1 => (((e14 (op (op x0 (op x0 (op x1 x1))) (op x1 x1)) x0).symm : (op (op x0 (op x0 (op x1 x1))) (op x1 x1)) = (i3 (op (op (op x0 (op x0 (op x1 x1))) (op x1 x1)) (op (op (op x0 (op x0 (op x1 x1))) (op x1 x1)) x0)) x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (e8 x0 (op x0 (op x1 x1)) x1 (op x1 x1))) : (i3 (op (op (op x0 (op x0 (op x1 x1))) (op x1 x1)) (op (op (op x0 (op x0 (op x1 x1))) (op x1 x1)) x0)) x0) = (i3 x1 x0)))
  have e49 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (i3 (i1 x1) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e9 x1).symm) : (op (op x0 (op x0 x1)) x1) = (op (op x0 (op x0 x1)) (op (i1 x1) (i1 x1)))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 h)) (op (i1 x1) (i1 x1)))) (e9 x1).symm) : (op (op x0 (op x0 x1)) (op (i1 x1) (i1 x1))) = (op (op x0 (op x0 (op (i1 x1) (i1 x1)))) (op (i1 x1) (i1 x1))))).trans ((e39 x0 (i1 x1)) : (op (op x0 (op x0 (op (i1 x1) (i1 x1)))) (op (i1 x1) (i1 x1))) = (i3 (i1 x1) x0)))
  have e54 : ∀ (x0 x1 x2 : M), (op (i3 x0 x1) (op (op (op x1 (op x1 x2)) x2) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op (op x1 (op x1 x2)) x2) x1))) (e39 x1 x0).symm) : (op (i3 x0 x1) (op (op (op x1 (op x1 x2)) x2) x1)) = (op (op (op x1 (op x1 (op x0 x0))) (op x0 x0)) (op (op (op x1 (op x1 x2)) x2) x1))).trans ((e8 x1 (op x1 (op x0 x0)) x0 x2) : (op (op (op x1 (op x1 (op x0 x0))) (op x0 x0)) (op (op (op x1 (op x1 x2)) x2) x1)) = x0))
  have e208 : ∀ (x0 x1 x2 : M), (op (i3 x0 x1) (op (i3 (i1 x2) x1) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i3 x0 x1) (op h x1))) (e49 x1 x2).symm) : (op (i3 x0 x1) (op (i3 (i1 x2) x1) x1)) = (op (i3 x0 x1) (op (op (op x1 (op x1 x2)) x2) x1))).trans ((e54 x0 x1 x2) : (op (i3 x0 x1) (op (op (op x1 (op x1 x2)) x2) x1)) = x0))
  have e209 : ∀ (x1 x2 x3 : M), (i3 (op x3 (op (i3 (i1 x2) x1) x1)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op (i3 (i1 x2) x1) x1))) (fun (h : M) => ⟨(i3 h x1), (e208 h x1 x2)⟩) (i3 (op x3 (op (i3 (i1 x2) x1) x1)) x1) x3 (e208 (op x3 (op (i3 (i1 x2) x1) x1)) x1 x2)
  have e210 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op (i3 (i1 x1) x2) x2)) x2) = x0 := fun x0 x1 x2 => ((e209 x2 x1 x0) : (i3 (op x0 (op (i3 (i1 x1) x2) x2)) x2) = x0)
  have e244 : ∀ (x0 x1 x2 : M), (i2 (op (i3 (i1 x0) x1) x1) x2) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (i2 (op (i3 (i1 x0) x1) x1) h)) (e210 x2 x0 x1).symm) : (i2 (op (i3 (i1 x0) x1) x1) x2) = (i2 (op (i3 (i1 x0) x1) x1) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1))).trans ((congrArg (fun (h : M) => (i2 h (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1))) (e12 x2 (op (i3 (i1 x0) x1) x1)).symm) : (i2 (op (i3 (i1 x0) x1) x1) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1)) = (i2 (i2 (op x2 (op (i3 (i1 x0) x1) x1)) x2) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1)))).trans ((congrArg (fun (h : M) => (i2 (i2 (op x2 (op (i3 (i1 x0) x1) x1)) h) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1))) (e210 x2 x0 x1).symm) : (i2 (i2 (op x2 (op (i3 (i1 x0) x1) x1)) x2) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1)) = (i2 (i2 (op x2 (op (i3 (i1 x0) x1) x1)) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1)) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1)))).trans ((e25 (op x2 (op (i3 (i1 x0) x1) x1)) x1) : (i2 (i2 (op x2 (op (i3 (i1 x0) x1) x1)) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1)) (i3 (op x2 (op (i3 (i1 x0) x1) x1)) x1)) = x1))
  obtain ⟨d2, e332⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (i3 (i1 x0) x0) x0) := ⟨fun x0 => (op (i3 (i1 x0) x0) x0), fun x0 => rfl⟩
  have e334 : ∀ (x0 x1 : M), (i2 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e332 x0)) : (i2 (d2 x0) x1) = (i2 (op (i3 (i1 x0) x0) x0) x1)).trans ((e244 x0 x0 x1) : (i2 (op (i3 (i1 x0) x0) x0) x1) = x0))
  have e351 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e334 x1 x0).symm) : (op x0 x1) = (op x0 (i2 (d2 x1) x0))).trans ((e11 x0 (d2 x1)) : (op x0 (i2 (d2 x1) x0)) = (d2 x1)))
  have e353 : ∀ (x0 x1 : M), (i3 (op x0 (d2 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 (d2 x1)) h)) (e334 x1 x0).symm) : (i3 (op x0 (d2 x1)) x1) = (i3 (op x0 (d2 x1)) (i2 (d2 x1) x0))).trans ((e21 x0 (d2 x1)) : (i3 (op x0 (d2 x1)) (i2 (d2 x1) x0)) = x0))
  have e402 : ∀ (x0 x1 : M), (i3 (d2 (d2 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x0)) (e351 x1 (d2 x0)).symm) : (i3 (d2 (d2 x0)) x0) = (i3 (op x1 (d2 x0)) x0)).trans ((e353 x1 x0) : (i3 (op x1 (d2 x0)) x0) = x1))
  intro ua ub
  exact (e402 ua ua).symm.trans (e402 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op x0 x0)) (op (op (op x1 (op x1 x3)) x3) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

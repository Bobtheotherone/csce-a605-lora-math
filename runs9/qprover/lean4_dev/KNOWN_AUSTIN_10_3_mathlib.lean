import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 (op (op x2 x2) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 (op (op x2 x2) x0))) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op (op x1 x1) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x0 (op (op x1 x1) x2))) x0) = x2)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 (op c900 (op (op c900 c900) c900))) c900)).trans ((congrArg (fun (h : M) => (op (op c900 (op c900 h)) c900)) s2_4) : (op (op c900 (op c900 (op (op c900 c900) c900))) c900) = (op (op c900 (op c900 (op (op c901 c901) c901))) c900))).trans ((s2_3 c900 c901 c901) : (op (op c900 (op c900 (op (op c901 c901) c901))) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c910 (op c910 c900)) = (op c910 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op (op x1 x1) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x0 (op (op x1 x1) x2))) x0) = x2)
    have s6_8 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s6_12 : (op c910 (op c910 c900)) = (op c910 (op c910 c901)) := (hyp : (op c910 (op c910 c900)) = (op c910 (op c910 c901)))
    have s6_15 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 h)) x0)) (s6_8 x1).symm) : (op (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 (op (op (i1 x1) (i1 x1)) (i1 x1)))) x0)).trans ((s6_7 x0 (i1 x1) (i1 x1)) : (op (op x0 (op x0 (op (op (i1 x1) (i1 x1)) (i1 x1)))) x0) = (i1 x1)))
    have s6_19 : (i1 c900) = (i1 c901) := ((((s6_15 c910 c900).symm : (i1 c900) = (op (op c910 (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s6_12) : (op (op c910 (op c910 c900)) c910) = (op (op c910 (op c910 c901)) c910))).trans ((s6_15 c910 c901) : (op (op c910 (op c910 c901)) c910) = (i1 c901)))
    have s6_22 : c900 = c901 := ((((((s6_8 c900).symm : c900 = (op (op (i1 c900) (i1 c900)) (i1 c900))).trans ((congrArg (fun (h : M) => (op (op h (i1 c900)) (i1 c900))) s6_19) : (op (op (i1 c900) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c900)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) h) (i1 c900))) s6_19) : (op (op (i1 c901) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) (i1 c901)) h)) s6_19) : (op (op (i1 c901) (i1 c901)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c901)))).trans ((s6_8 c901) : (op (op (i1 c901) (i1 c901)) (i1 c901)) = c901))
    exact (s6_22 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (op x1 (i3 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x1 x0))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x1 x0))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 (op x1 x0)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 (op x1 x0)) x1) x0 (e6 x1 (op x1 (op x1 x0)))
  have e8 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op (op x1 x1) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x0 (op (op x1 x1) x2))) x0) = x2)
  have e13 : ∀ (x0 x1 : M), (op x0 (op x0 (i3 x1 x0))) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (op x0 (i3 x1 x0))) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 (op x0 x1)) x0) = x1)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e16 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e26 : ∀ (x0 x2 : M), (op x0 (i3 (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (i3 h x0)), (e13 x0 h)⟩) (op x0 (i3 (op x0 x2) x0)) x2 (e13 x0 (op x0 x2))
  have e27 : ∀ (x0 x1 : M), (op x0 (i3 (op x0 x1) x0)) = x1 := fun x0 x1 => ((e26 x0 x1) : (op x0 (i3 (op x0 x1) x0)) = x1)
  have e33 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = (i3 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (i3 h x0))) (e27 x0 x1).symm) : (op x0 (i3 x1 x0)) = (op x0 (i3 (op x0 (i3 (op x0 x1) x0)) x0))).trans ((e27 x0 (i3 (op x0 x1) x0)) : (op x0 (i3 (op x0 (i3 (op x0 x1) x0)) x0)) = (i3 (op x0 x1) x0)))
  have e37 : ∀ (x0 x1 x3 : M), (op x0 (op x0 (op (op x1 x1) (op x3 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op x0 (op (op x1 x1) h))), (e8 x0 x1 h)⟩) (op x0 (op x0 (op (op x1 x1) (op x3 x0)))) x3 (e8 x0 x1 (op x3 x0))
  obtain ⟨d2, e38⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op x1 (op (op x0 x0) x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op x0 x0) x0))), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e38 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (op x1 (op (op x0 x0) x0))) x1)).trans ((e8 x1 x0 x0) : (op (op x1 (op x1 (op (op x0 x0) x0))) x1) = x0))
  have e41 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e38 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))))).trans ((e37 x1 (op x0 x1) x0) : (op x1 (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1)))) = x0))
  have e43 : ∀ (x0 x1 x3 : M), (op x0 (op (op x1 x1) (op (op x0 x3) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(op x0 (op (op x1 x1) h)), (e8 x0 x1 h)⟩) (op x0 (op (op x1 x1) (op (op x0 x3) x0))) x3 (e8 x0 x1 (op (op x0 x3) x0))
  obtain ⟨d3, e44⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op x1 (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e45 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x1).symm) : (op x0 (d1 x1)) = (op x0 (op (op x1 x1) x1))).trans ((e44 x1 x0).symm : (op x0 (op (op x1 x1) x1)) = (d3 x1 x0)))
  have e46 : ∀ (x0 x1 : M), (op (op x0 (d3 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e44 x1 x0)) : (op (op x0 (d3 x1 x0)) x0) = (op (op x0 (op x0 (op (op x1 x1) x1))) x0)).trans ((e8 x0 x1 x1) : (op (op x0 (op x0 (op (op x1 x1) x1))) x0) = x1))
  have e47 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => (((e44 (op (op x0 x1) x0) x0) : (d3 (op (op x0 x1) x0) x0) = (op x0 (op (op (op (op x0 x1) x0) (op (op x0 x1) x0)) (op (op x0 x1) x0)))).trans ((e43 x0 (op (op x0 x1) x0) x1) : (op x0 (op (op (op (op x0 x1) x0) (op (op x0 x1) x0)) (op (op x0 x1) x0))) = x1))
  have e49 : ∀ (x0 x1 x3 : M), (op (op x1 x1) (op (op x0 (op x0 x3)) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 (op x0 h)) x0)) (fun (h : M) => ⟨(op (op x1 x1) h), (e8 x0 x1 h)⟩) (op (op x1 x1) (op (op x0 (op x0 x3)) x0)) x3 (e8 x0 x1 (op (op x0 (op x0 x3)) x0))
  obtain ⟨d4, e50⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e51 : ∀ (x0 : M), (d1 x0) = (d4 x0) := fun x0 => (((e17 x0).symm : (d1 x0) = (op (op x0 x0) x0)).trans ((e50 x0).symm : (op (op x0 x0) x0) = (d4 x0)))
  have e53 : ∀ (x0 x1 : M), (d4 (op (op x0 (op x0 x1)) x0)) = x1 := fun x0 x1 => (((e50 (op (op x0 (op x0 x1)) x0)) : (d4 (op (op x0 (op x0 x1)) x0)) = (op (op (op (op x0 (op x0 x1)) x0) (op (op x0 (op x0 x1)) x0)) (op (op x0 (op x0 x1)) x0))).trans ((e49 x0 (op (op x0 (op x0 x1)) x0) x1) : (op (op (op (op x0 (op x0 x1)) x0) (op (op x0 (op x0 x1)) x0)) (op (op x0 (op x0 x1)) x0)) = x1))
  have e65 : ∀ (x0 : M), (d2 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e17 x0).symm) : (d2 (d1 x0) x0) = (d2 (op (op x0 x0) x0) x0)).trans ((e41 (op x0 x0) x0) : (d2 (op (op x0 x0) x0) x0) = (op x0 x0)))
  have e74 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e41 (op x0 (d3 x1 x0)) x0).symm : (op x0 (d3 x1 x0)) = (d2 (op (op x0 (d3 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e46 x0 x1)) : (d2 (op (op x0 (d3 x1 x0)) x0) x0) = (d2 x1 x0)))
  have e76 : ∀ (x0 : M), (d3 (d4 x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d3 h x0)) (e51 x0).symm) : (d3 (d4 x0) x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e17 x0).symm) : (d3 (d1 x0) x0) = (d3 (op (op x0 x0) x0) x0))).trans ((e47 x0 x0) : (d3 (op (op x0 x0) x0) x0) = x0))
  have e84 : ∀ (x0 x1 : M), (op x0 (d4 x1)) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e51 x1).symm) : (op x0 (d4 x1)) = (op x0 (d1 x1))).trans ((e45 x0 x1) : (op x0 (d1 x1)) = (d3 x1 x0)))
  have e94 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) (d4 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d4 x0))) (e84 x1 x0).symm) : (d2 (d3 x0 x1) (d4 x0)) = (d2 (op x1 (d4 x0)) (d4 x0))).trans ((e41 x1 (d4 x0)) : (d2 (op x1 (d4 x0)) (d4 x0)) = x1))
  have e98 : ∀ (x0 x2 : M), (op (op x0 (op x0 (d4 x2))) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 h)) (fun (h : M) => ⟨(op (op x0 (op x0 h)) x0), (e53 x0 h)⟩) (op (op x0 (op x0 (d4 x2))) x0) x2 (e53 x0 (d4 x2))
  obtain ⟨d5, e99⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (op x0 (op x0 x0)) x0) := ⟨fun x0 => (op (op x0 (op x0 x0)) x0), fun x0 => rfl⟩
  have e101 : ∀ (x0 : M), (d4 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e99 x0)) : (d4 (d5 x0)) = (d4 (op (op x0 (op x0 x0)) x0))).trans ((e53 x0 x0) : (d4 (op (op x0 (op x0 x0)) x0)) = x0))
  have e102 : ∀ (x0 : M), (d5 (d4 x0)) = x0 := fun x0 => (((e99 (d4 x0)) : (d5 (d4 x0)) = (op (op (d4 x0) (op (d4 x0) (d4 x0))) (d4 x0))).trans ((e98 (d4 x0) x0) : (op (op (d4 x0) (op (d4 x0) (d4 x0))) (d4 x0)) = x0))
  have e107 : ∀ (x0 x1 : M), (d4 (op x0 x1)) = (i3 x0 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (d4 (op h x1))) (e14 x1 x0).symm) : (d4 (op x0 x1)) = (d4 (op (i3 (op x1 (op x1 x0)) x1) x1))).trans ((congrArg (fun (h : M) => (d4 (op h x1))) (e33 x1 (op x1 x0)).symm) : (d4 (op (i3 (op x1 (op x1 x0)) x1) x1)) = (d4 (op (op x1 (i3 (op x1 x0) x1)) x1)))).trans ((congrArg (fun (h : M) => (d4 (op (op x1 h) x1))) (e33 x1 x0).symm) : (d4 (op (op x1 (i3 (op x1 x0) x1)) x1)) = (d4 (op (op x1 (op x1 (i3 x0 x1))) x1)))).trans ((e53 x1 (i3 x0 x1)) : (d4 (op (op x1 (op x1 (i3 x0 x1))) x1)) = (i3 x0 x1)))
  have e108 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d4 x1) := fun x0 x1 => (((e53 x0 (op (op x0 x0) x1)).symm : (op (op x0 x0) x1) = (d4 (op (op x0 (op x0 (op (op x0 x0) x1))) x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e8 x0 x0 x1)) : (d4 (op (op x0 (op x0 (op (op x0 x0) x1))) x0)) = (d4 x1)))
  have e115 : ∀ (x0 x1 : M), (d3 (d5 x0) x1) = (op x1 x0) := fun x0 x1 => (((e84 x1 (d5 x0)).symm : (d3 (d5 x0) x1) = (op x1 (d4 (d5 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e101 x0)) : (op x1 (d4 (d5 x0))) = (op x1 x0)))
  have e148 : ∀ (x0 : M), (d2 (d4 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e51 x0).symm) : (d2 (d4 x0) x0) = (d2 (d1 x0) x0)).trans ((e65 x0) : (d2 (d1 x0) x0) = (op x0 x0)))
  have e159 : ∀ (x0 : M), (d2 x0 (d4 (d4 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h (d4 (d4 x0)))) (e76 x0).symm) : (d2 x0 (d4 (d4 x0))) = (d2 (d3 (d4 x0) x0) (d4 (d4 x0)))).trans ((e94 (d4 x0) x0) : (d2 (d3 (d4 x0) x0) (d4 (d4 x0))) = x0))
  have e162 : ∀ (x0 : M), (i3 (op x0 x0) x0) = (d4 (d4 x0)) := fun x0 => ((((e107 (op x0 x0) x0).symm : (i3 (op x0 x0) x0) = (d4 (op (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e17 x0)) : (d4 (op (op x0 x0) x0)) = (d4 (d1 x0)))).trans ((congrArg (fun (h : M) => (d4 h)) (e51 x0)) : (d4 (d1 x0)) = (d4 (d4 x0))))
  have e168 : ∀ (x0 x1 : M), (d5 (i3 x0 x1)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h)) (e107 x0 x1).symm) : (d5 (i3 x0 x1)) = (d5 (d4 (op x0 x1)))).trans ((e102 (op x0 x1)) : (d5 (d4 (op x0 x1))) = (op x0 x1)))
  have e178 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e148 x0).symm : (op x0 x0) = (d2 (d4 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e108 x1 x0).symm) : (d2 (d4 x0) x0) = (d2 (op (op x1 x1) x0) x0))).trans ((e41 (op x1 x1) x0) : (d2 (op (op x1 x1) x0) x0) = (op x1 x1)))
  have e186 : ∀ (x0 x1 : M), (op (i3 x0 x0) x1) = (d4 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e107 x0 x0).symm) : (op (i3 x0 x0) x1) = (op (d4 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e108 x0 (op x0 x0)).symm) : (op (d4 (op x0 x0)) x1) = (op (op (op x0 x0) (op x0 x0)) x1))).trans ((e108 (op x0 x0) x1) : (op (op (op x0 x0) (op x0 x0)) x1) = (d4 x1)))
  have e188 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e178 x1 x0).symm) : (d2 (op x0 x0) x1) = (d2 (op x1 x1) x1)).trans ((e41 x1 x1) : (d2 (op x1 x1) x1) = x1))
  have e192 : ∀ (x0 x1 : M), (i3 x0 x0) = (i3 x1 x1) := fun x0 x1 => ((((e107 x0 x0).symm : (i3 x0 x0) = (d4 (op x0 x0))).trans ((congrArg (fun (h : M) => (d4 h)) (e178 x1 x0).symm) : (d4 (op x0 x0)) = (d4 (op x1 x1)))).trans ((e107 x1 x1) : (d4 (op x1 x1)) = (i3 x1 x1)))
  have e195 : ∀ (x0 : M), (d4 (i3 x0 x0)) = (op x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (d4 h)) (e107 x0 x0).symm) : (d4 (i3 x0 x0)) = (d4 (d4 (op x0 x0)))).trans ((e188 x0 (d4 (d4 (op x0 x0)))).symm : (d4 (d4 (op x0 x0))) = (d2 (op x0 x0) (d4 (d4 (op x0 x0)))))).trans ((e159 (op x0 x0)) : (d2 (op x0 x0) (d4 (d4 (op x0 x0)))) = (op x0 x0)))
  have e217 : ∀ (x0 x1 : M), (i3 (d4 (d4 x0)) (i3 x1 x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i3 (d4 h) (i3 x1 x1))) (e186 x1 x0).symm) : (i3 (d4 (d4 x0)) (i3 x1 x1)) = (i3 (d4 (op (i3 x1 x1) x0)) (i3 x1 x1))).trans ((congrArg (fun (h : M) => (i3 h (i3 x1 x1))) (e186 x1 (op (i3 x1 x1) x0)).symm) : (i3 (d4 (op (i3 x1 x1) x0)) (i3 x1 x1)) = (i3 (op (i3 x1 x1) (op (i3 x1 x1) x0)) (i3 x1 x1)))).trans ((e14 (i3 x1 x1) x0) : (i3 (op (i3 x1 x1) (op (i3 x1 x1) x0)) (i3 x1 x1)) = x0))
  have e243 : ∀ (x0 : M), (op x0 x0) = (i3 x0 x0) := fun x0 => ((((((e195 x0).symm : (op x0 x0) = (d4 (i3 x0 x0))).trans ((e186 x0 (i3 x0 x0)).symm : (d4 (i3 x0 x0)) = (op (i3 x0 x0) (i3 x0 x0)))).trans ((e148 (i3 x0 x0)).symm : (op (i3 x0 x0) (i3 x0 x0)) = (d2 (d4 (i3 x0 x0)) (i3 x0 x0)))).trans ((congrArg (fun (h : M) => (d2 h (i3 x0 x0))) (e195 x0)) : (d2 (d4 (i3 x0 x0)) (i3 x0 x0)) = (d2 (op x0 x0) (i3 x0 x0)))).trans ((e188 x0 (i3 x0 x0)) : (d2 (op x0 x0) (i3 x0 x0)) = (i3 x0 x0)))
  have e306 : ∀ (x0 : M), (i3 (i3 x0 x0) x0) = (d4 (d4 x0)) := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e243 x0).symm) : (i3 (i3 x0 x0) x0) = (i3 (op x0 x0) x0)).trans ((e162 x0) : (i3 (op x0 x0) x0) = (d4 (d4 x0))))
  have e307 : ∀ (x0 : M), (i3 (d4 (d4 x0)) x0) = x0 := fun x0 => ((((((((congrArg (fun (h : M) => (i3 h x0)) (e306 x0).symm) : (i3 (d4 (d4 x0)) x0) = (i3 (i3 (i3 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (i3 (i3 h x0) x0)) (e243 x0).symm) : (i3 (i3 (i3 x0 x0) x0) x0) = (i3 (i3 (op x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (i3 h x0)) (e33 x0 x0).symm) : (i3 (i3 (op x0 x0) x0) x0) = (i3 (op x0 (i3 x0 x0)) x0))).trans ((e33 x0 (i3 x0 x0)).symm : (i3 (op x0 (i3 x0 x0)) x0) = (op x0 (i3 (i3 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e306 x0)) : (op x0 (i3 (i3 x0 x0) x0)) = (op x0 (d4 (d4 x0))))).trans ((e84 x0 (d4 x0)) : (op x0 (d4 (d4 x0))) = (d3 (d4 x0) x0))).trans ((e76 x0) : (d3 (d4 x0) x0) = x0))
  have e312 : ∀ (x0 : M), (op (d4 (d4 x0)) x0) = (d5 x0) := fun x0 => (((e168 (d4 (d4 x0)) x0).symm : (op (d4 (d4 x0)) x0) = (d5 (i3 (d4 (d4 x0)) x0))).trans ((congrArg (fun (h : M) => (d5 h)) (e307 x0)) : (d5 (i3 (d4 (d4 x0)) x0)) = (d5 x0)))
  have e319 : ∀ (x0 : M), (d3 x0 (d4 (d4 (d4 x0)))) = x0 := fun x0 => ((((e84 (d4 (d4 (d4 x0))) x0).symm : (d3 x0 (d4 (d4 (d4 x0)))) = (op (d4 (d4 (d4 x0))) (d4 x0))).trans ((e312 (d4 x0)) : (op (d4 (d4 (d4 x0))) (d4 x0)) = (d5 (d4 x0)))).trans ((e102 x0) : (d5 (d4 x0)) = x0))
  have e353 : ∀ (x1 x2 : M), (d4 (d4 (i3 x2 (i3 x1 x1)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 h (i3 x1 x1))) (fun (h : M) => ⟨(d4 (d4 h)), (e217 h x1)⟩) (d4 (d4 (i3 x2 (i3 x1 x1)))) x2 (e217 (i3 x2 (i3 x1 x1)) x1)
  have e354 : ∀ (x0 x1 : M), (d4 (d4 (i3 x0 (i3 x1 x1)))) = x0 := fun x0 x1 => ((e353 x1 x0) : (d4 (d4 (i3 x0 (i3 x1 x1)))) = x0)
  have e363 : ∀ (x1 x2 : M), (i3 (d4 (d4 x2)) (i3 x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d4 (d4 h))) (fun (h : M) => ⟨(i3 h (i3 x1 x1)), (e354 h x1)⟩) (i3 (d4 (d4 x2)) (i3 x1 x1)) x2 (e354 (d4 (d4 x2)) x1)
  obtain ⟨d6, e364⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (i3 x0 (i3 x0 x0)) := ⟨fun x0 => (i3 x0 (i3 x0 x0)), fun x0 => rfl⟩
  have e365 : ∀ (x0 : M), (i3 x0 (i3 x0 x0)) = (d6 x0) := fun x0 => ((e364 x0).symm : (i3 x0 (i3 x0 x0)) = (d6 x0))
  have e366 : ∀ (x0 : M), (d4 (d4 (d6 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 (d4 h))) (e364 x0)) : (d4 (d4 (d6 x0))) = (d4 (d4 (i3 x0 (i3 x0 x0))))).trans ((e354 x0 x0) : (d4 (d4 (i3 x0 (i3 x0 x0)))) = x0))
  have e367 : ∀ (x0 : M), (d6 (d4 (d4 x0))) = x0 := fun x0 => (((e364 (d4 (d4 x0))) : (d6 (d4 (d4 x0))) = (i3 (d4 (d4 x0)) (i3 (d4 (d4 x0)) (d4 (d4 x0))))).trans ((e363 (d4 (d4 x0)) x0) : (i3 (d4 (d4 x0)) (i3 (d4 (d4 x0)) (d4 (d4 x0)))) = x0))
  have e397 : ∀ (x0 : M), (d4 (d6 x0)) = (d5 x0) := fun x0 => (((e102 (d4 (d6 x0))).symm : (d4 (d6 x0)) = (d5 (d4 (d4 (d6 x0))))).trans ((congrArg (fun (h : M) => (d5 h)) (e366 x0)) : (d5 (d4 (d4 (d6 x0)))) = (d5 x0)))
  have e416 : ∀ (x0 : M), (d6 (d4 x0)) = (d5 x0) := fun x0 => (((congrArg (fun (h : M) => (d6 (d4 h))) (e101 x0).symm) : (d6 (d4 x0)) = (d6 (d4 (d4 (d5 x0))))).trans ((e367 (d5 x0)) : (d6 (d4 (d4 (d5 x0)))) = (d5 x0)))
  have e422 : ∀ (x0 : M), (d4 (d4 x0)) = (d5 (d6 x0)) := fun x0 => ((((((e306 x0).symm : (d4 (d4 x0)) = (i3 (i3 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (e243 x0).symm) : (i3 (i3 x0 x0) x0) = (i3 (op x0 x0) x0))).trans ((e33 x0 x0).symm : (i3 (op x0 x0) x0) = (op x0 (i3 x0 x0)))).trans ((e168 x0 (i3 x0 x0)).symm : (op x0 (i3 x0 x0)) = (d5 (i3 x0 (i3 x0 x0))))).trans ((congrArg (fun (h : M) => (d5 h)) (e365 x0)) : (d5 (i3 x0 (i3 x0 x0))) = (d5 (d6 x0))))
  have e468 : ∀ (x0 : M), (d5 (d5 x0)) = (d6 x0) := fun x0 => (((congrArg (fun (h : M) => (d5 h)) (e397 x0).symm) : (d5 (d5 x0)) = (d5 (d4 (d6 x0)))).trans ((e102 (d6 x0)) : (d5 (d4 (d6 x0))) = (d6 x0)))
  have e469 : ∀ (x0 : M), (op (d6 x0) x0) = (d6 x0) := fun x0 => ((((e115 x0 (d6 x0)).symm : (op (d6 x0) x0) = (d3 (d5 x0) (d6 x0))).trans ((congrArg (fun (h : M) => (d3 h (d6 x0))) (e397 x0).symm) : (d3 (d5 x0) (d6 x0)) = (d3 (d4 (d6 x0)) (d6 x0)))).trans ((e76 (d6 x0)) : (d3 (d4 (d6 x0)) (d6 x0)) = (d6 x0)))
  have e482 : ∀ (x0 : M), (d5 (d6 x0)) = (d6 (d5 x0)) := fun x0 => (((e416 (d6 x0)).symm : (d5 (d6 x0)) = (d6 (d4 (d6 x0)))).trans ((congrArg (fun (h : M) => (d6 h)) (e397 x0)) : (d6 (d4 (d6 x0))) = (d6 (d5 x0))))
  have e536 : ∀ (x0 : M), (d3 x0 (d6 x0)) = x0 := fun x0 => ((((((congrArg (fun (h : M) => (d3 x0 h)) (e468 x0).symm) : (d3 x0 (d6 x0)) = (d3 x0 (d5 (d5 x0)))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e397 (d5 x0)).symm) : (d3 x0 (d5 (d5 x0))) = (d3 x0 (d4 (d6 (d5 x0)))))).trans ((congrArg (fun (h : M) => (d3 x0 (d4 h))) (e482 x0).symm) : (d3 x0 (d4 (d6 (d5 x0)))) = (d3 x0 (d4 (d5 (d6 x0)))))).trans ((congrArg (fun (h : M) => (d3 x0 (d4 h))) (e422 x0).symm) : (d3 x0 (d4 (d5 (d6 x0)))) = (d3 x0 (d4 (d4 (d4 x0)))))).trans ((e319 x0) : (d3 x0 (d4 (d4 (d4 x0)))) = x0))
  have e538 : ∀ (x0 : M), (d2 x0 (d6 x0)) = (d6 x0) := fun x0 => ((((e74 (d6 x0) x0).symm : (d2 x0 (d6 x0)) = (op (d6 x0) (d3 x0 (d6 x0)))).trans ((congrArg (fun (h : M) => (op (d6 x0) h)) (e536 x0)) : (op (d6 x0) (d3 x0 (d6 x0))) = (op (d6 x0) x0))).trans ((e469 x0) : (op (d6 x0) x0) = (d6 x0)))
  have e545 : ∀ (x0 : M), (i3 (d6 x0) (d6 x0)) = x0 := fun x0 => ((((e243 (d6 x0)).symm : (i3 (d6 x0) (d6 x0)) = (op (d6 x0) (d6 x0))).trans ((congrArg (fun (h : M) => (op h (d6 x0))) (e538 x0).symm) : (op (d6 x0) (d6 x0)) = (op (d2 x0 (d6 x0)) (d6 x0)))).trans ((e40 x0 (d6 x0)) : (op (d2 x0 (d6 x0)) (d6 x0)) = x0))
  have e549 : ∀ (x0 x1 : M), (i3 x0 x0) = x1 := fun x0 x1 => (((e192 (d6 x1) x0).symm : (i3 x0 x0) = (i3 (d6 x1) (d6 x1))).trans ((e545 x1) : (i3 (d6 x1) (d6 x1)) = x1))
  intro ua ub
  exact (e549 ua ua).symm.trans (e549 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 (op (op x2 x2) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

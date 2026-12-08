import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) (op (op x0 x0) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) (op (op x0 x0) x0)) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x2) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x2) x2)) x0) = x2)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 c900) c900) c900) h) c900)) s2_4) : (op (op (op (op (op c900 c900) c900) c900) (op (op c900 c900) c900)) c900) = (op (op (op (op (op c900 c900) c900) c900) (op (op c901 c901) c901)) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op (op c900 c900) c900) c900) (op (op c901 c901) c901)) c900) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op (op c900 c910) c900) c900) = (op (op (op c901 c910) c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x2) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x2) x2)) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s4_8 : (op (op (op c900 c910) c900) c900) = (op (op (op c901 c910) c901) c901) := (hyp : (op (op (op c900 c910) c900) c900) = (op (op (op c901 c910) c901) c901))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) x2) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x0) x0) h) x0)) (s4_6 x2).symm) : (op (op (op (op (op x0 x1) x0) x0) x2) x0) = (op (op (op (op (op x0 x1) x0) x0) (op (op (i1 x2) (i1 x2)) (i1 x2))) x0)).trans ((s4_5 x0 x1 (i1 x2)) : (op (op (op (op (op x0 x1) x0) x0) (op (op (i1 x2) (i1 x2)) (i1 x2))) x0) = (i1 x2)))
    have s4_14 : ∀ (x0 x1 : M), (op (op (op x0 (i1 x0)) x1) (i1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op h (i1 x0)) x1) (i1 x0))) (s4_6 x0).symm) : (op (op (op x0 (i1 x0)) x1) (i1 x0)) = (op (op (op (op (op (i1 x0) (i1 x0)) (i1 x0)) (i1 x0)) x1) (i1 x0))).trans ((s4_11 (i1 x0) (i1 x0) x1) : (op (op (op (op (op (i1 x0) (i1 x0)) (i1 x0)) (i1 x0)) x1) (i1 x0)) = (i1 x1)))
    have s4_19 : ∀ (x0 x1 : M), (op (i1 (i1 (op (op (op x0 x1) x0) x0))) (i1 (op (op (op x0 x1) x0) x0))) = (i1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i1 (op (op (op x0 x1) x0) x0)))) (s4_11 x0 x1 (i1 (op (op (op x0 x1) x0) x0))).symm) : (op (i1 (i1 (op (op (op x0 x1) x0) x0))) (i1 (op (op (op x0 x1) x0) x0))) = (op (op (op (op (op (op x0 x1) x0) x0) (i1 (op (op (op x0 x1) x0) x0))) x0) (i1 (op (op (op x0 x1) x0) x0)))).trans ((s4_14 (op (op (op x0 x1) x0) x0) x0) : (op (op (op (op (op (op x0 x1) x0) x0) (i1 (op (op (op x0 x1) x0) x0))) x0) (i1 (op (op (op x0 x1) x0) x0))) = (i1 x0)))
    have s4_27 : (i1 c900) = (i1 c901) := (((((s4_19 c900 c910).symm : (i1 c900) = (op (i1 (i1 (op (op (op c900 c910) c900) c900))) (i1 (op (op (op c900 c910) c900) c900)))).trans ((congrArg (fun (h : M) => (op (i1 (i1 h)) (i1 (op (op (op c900 c910) c900) c900)))) s4_8) : (op (i1 (i1 (op (op (op c900 c910) c900) c900))) (i1 (op (op (op c900 c910) c900) c900))) = (op (i1 (i1 (op (op (op c901 c910) c901) c901))) (i1 (op (op (op c900 c910) c900) c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 (op (op (op c901 c910) c901) c901))) (i1 h))) s4_8) : (op (i1 (i1 (op (op (op c901 c910) c901) c901))) (i1 (op (op (op c900 c910) c900) c900))) = (op (i1 (i1 (op (op (op c901 c910) c901) c901))) (i1 (op (op (op c901 c910) c901) c901))))).trans ((s4_19 c901 c910) : (op (i1 (i1 (op (op (op c901 c910) c901) c901))) (i1 (op (op (op c901 c910) c901) c901))) = (i1 c901)))
    have s4_29 : c900 = c901 := ((((((s4_6 c900).symm : c900 = (op (op (i1 c900) (i1 c900)) (i1 c900))).trans ((congrArg (fun (h : M) => (op (op h (i1 c900)) (i1 c900))) s4_27) : (op (op (i1 c900) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c900)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) h) (i1 c900))) s4_27) : (op (op (i1 c901) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) (i1 c901)) h)) s4_27) : (op (op (i1 c901) (i1 c901)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c901)))).trans ((s4_6 c901) : (op (op (i1 c901) (i1 c901)) (i1 c901)) = c901))
    exact (s4_29 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i2 x2 x1) x1) (i2 x2 x1)) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op (op x0 x1) x0) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op (op x0 x1) x0) x0) x1) x0 (e4 x1 (op (op (op x0 x1) x0) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x2) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x2) x2)) x0) = x2)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op (op x0 x1) x0) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op (op x0 x1) x0) x0) x1) = x0)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x1 x2 : M), (op (op (op (i2 x2 x1) x1) (i2 x2 x1)) (i2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(op (op (op h x1) h) h), (e10 h x1)⟩) (op (op (op (i2 x2 x1) x1) (i2 x2 x1)) (i2 x2 x1)) x2 (e10 (i2 x2 x1) x1)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x0) x0) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x0), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (op (op x0 x1) x0) x0) = (d2 x0 x1))
  have e22 : ∀ (x0 x1 : M), (d2 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((e19 (i2 x0 x1) x1) : (d2 (i2 x0 x1) x1) = (op (op (op (i2 x0 x1) x1) (i2 x0 x1)) (i2 x0 x1))).trans ((e18 x1 x0) : (op (op (op (i2 x0 x1) x1) (i2 x0 x1)) (i2 x0 x1)) = x0))
  have e27 : ∀ (x0 : M), (op (d1 x0) x0) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e13 x0).symm) : (op (d1 x0) x0) = (op (op (op x0 x0) x0) x0)).trans ((e20 x0 x0) : (op (op (op x0 x0) x0) x0) = (d2 x0 x0)))
  have e37 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) (d1 x2)) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d2 x0 x1) h) x0)) (e13 x2).symm) : (op (op (d2 x0 x1) (d1 x2)) x0) = (op (op (d2 x0 x1) (op (op x2 x2) x2)) x0)).trans ((congrArg (fun (h : M) => (op (op h (op (op x2 x2) x2)) x0)) (e20 x0 x1).symm) : (op (op (d2 x0 x1) (op (op x2 x2) x2)) x0) = (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x2) x2)) x0))).trans ((e6 x0 x1 x2) : (op (op (op (op (op x0 x1) x0) x0) (op (op x2 x2) x2)) x0) = x2))
  have e38 : ∀ (x0 x1 x3 : M), (op (d2 x0 x1) (d1 (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (d2 x0 x1) (d1 h)), (e37 x0 x1 h)⟩) (op (d2 x0 x1) (d1 (op x3 x0))) x3 (e37 x0 x1 (op x3 x0))
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x1 x0) (d1 x0)) := ⟨fun x0 x1 => (op (d2 x1 x0) (d1 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (d2 x0 x1) (d1 x1)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op (d2 x0 x1) (d1 x1)) = (d3 x1 x0))
  have e41 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e39 x0 x1)) : (op (d3 x0 x1) x1) = (op (op (d2 x1 x0) (d1 x0)) x1)).trans ((e37 x1 x0 x0) : (op (op (d2 x1 x0) (d1 x0)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e39 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (d2 x1 (op x0 x1)) (d1 (op x0 x1)))).trans ((e38 x1 (op x0 x1) x0) : (op (d2 x1 (op x0 x1)) (d1 (op x0 x1))) = x0))
  have e43 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (d1 (op x2 x0))) = x2 := fun x0 x1 x2 => ((e38 x0 x1 x2) : (op (d2 x0 x1) (d1 (op x2 x0))) = x2)
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1)) (i2 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d1 x1)) (i2 x0 x2))) (e22 x0 x2).symm) : (op (op x0 (d1 x1)) (i2 x0 x2)) = (op (op (d2 (i2 x0 x2) x2) (d1 x1)) (i2 x0 x2))).trans ((e37 (i2 x0 x2) x2 x1) : (op (op (d2 (i2 x0 x2) x2) (d1 x1)) (i2 x0 x2)) = x1))
  have e55 : ∀ (x0 : M), (d3 (d2 x0 x0) x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e27 x0).symm) : (d3 (d2 x0 x0) x0) = (d3 (op (d1 x0) x0) x0)).trans ((e42 (d1 x0) x0) : (d3 (op (d1 x0) x0) x0) = (d1 x0)))
  have e63 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) (d1 x0)) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d1 x0))) (e40 x1 x0).symm) : (d3 (d3 x0 x1) (d1 x0)) = (d3 (op (d2 x1 x0) (d1 x0)) (d1 x0))).trans ((e42 (d2 x1 x0) (d1 x0)) : (d3 (op (d2 x1 x0) (d1 x0)) (d1 x0)) = (d2 x1 x0)))
  have e73 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d3 x2 (d1 (op x2 x0))) := fun x0 x1 x2 => (((e42 (d2 x0 x1) (d1 (op x2 x0))).symm : (d2 x0 x1) = (d3 (op (d2 x0 x1) (d1 (op x2 x0))) (d1 (op x2 x0)))).trans ((congrArg (fun (h : M) => (d3 h (d1 (op x2 x0)))) (e43 x0 x1 x2)) : (d3 (op (d2 x0 x1) (d1 (op x2 x0))) (d1 (op x2 x0))) = (d3 x2 (d1 (op x2 x0)))))
  have e94 : ∀ (x0 x1 x2 : M), (op x0 (i2 (d3 x0 (d1 x1)) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i2 (d3 x0 (d1 x1)) x2))) (e41 x0 (d1 x1)).symm) : (op x0 (i2 (d3 x0 (d1 x1)) x2)) = (op (op (d3 x0 (d1 x1)) (d1 x1)) (i2 (d3 x0 (d1 x1)) x2))).trans ((e47 (d3 x0 (d1 x1)) x1 x2) : (op (op (d3 x0 (d1 x1)) (d1 x1)) (i2 (d3 x0 (d1 x1)) x2)) = x1))
  have e124 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e63 x1 x0).symm : (d2 x0 x1) = (d3 (d3 x1 x0) (d1 x1))).trans ((congrArg (fun (h : M) => (d3 (d3 x1 x0) (d1 h))) (e41 x1 x0).symm) : (d3 (d3 x1 x0) (d1 x1)) = (d3 (d3 x1 x0) (d1 (op (d3 x1 x0) x0))))).trans ((e73 x0 x2 (d3 x1 x0)).symm : (d3 (d3 x1 x0) (d1 (op (d3 x1 x0) x0))) = (d2 x0 x2)))
  have e134 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0)) (e124 x0 x0 x1).symm) : (d3 (d2 x0 x1) x0) = (d3 (d2 x0 x0) x0)).trans ((e55 x0) : (d3 (d2 x0 x0) x0) = (d1 x0)))
  have e140 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => ((((e27 x0).symm : (d2 x0 x0) = (op (d1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e134 x0 x1).symm) : (op (d1 x0) x0) = (op (d3 (d2 x0 x1) x0) x0))).trans ((e41 (d2 x0 x1) x0) : (op (d3 (d2 x0 x1) x0) x0) = (d2 x0 x1)))
  have e188 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 x1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op h x1) x1)) (e94 x1 x0 x0).symm) : (op (op x0 x1) x1) = (op (op (op x1 (i2 (d3 x1 (d1 x0)) x0)) x1) x1)).trans ((e20 x1 (i2 (d3 x1 (d1 x0)) x0)) : (op (op (op x1 (i2 (d3 x1 (d1 x0)) x0)) x1) x1) = (d2 x1 (i2 (d3 x1 (d1 x0)) x0)))).trans ((e140 x1 (i2 (d3 x1 (d1 x0)) x0)).symm : (d2 x1 (i2 (d3 x1 (d1 x0)) x0)) = (d2 x1 x1)))
  have e195 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1) := fun x0 x1 => ((((e42 (op x0 x1) x1).symm : (op x0 x1) = (d3 (op (op x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e188 x0 x1)) : (d3 (op (op x0 x1) x1) x1) = (d3 (d2 x1 x1) x1))).trans ((e134 x1 x1) : (d3 (d2 x1 x1) x1) = (d1 x1)))
  have e219 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((e195 (d3 x1 x0) x0).symm : (d1 x0) = (op (d3 x1 x0) x0)).trans ((e41 x1 x0) : (op (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e219 ua ua).symm.trans (e219 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) (op (op x0 x0) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

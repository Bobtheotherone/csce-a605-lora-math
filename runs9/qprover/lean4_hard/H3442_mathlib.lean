import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x2 x0) x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x2 x0) x2)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op (op c900 (op (op c910 c900) c910)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h c910)) c900) c900)) s2_4) : (op (op (op c900 (op (op c910 c900) c910)) c900) c900) = (op (op (op c900 (op (op c910 c901) c910)) c900) c900))).trans ((s2_3 c900 c910 c901) : (op (op (op c900 (op (op c910 c901) c910)) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x2)
    have s4_8 : (op (op c910 c900) c910) = (op (op c910 c901) c910) := (hyp : (op (op c910 c900) c910) = (op (op c910 c901) c910))
    have s4_12 : c900 = c901 := ((((s4_5 c900 c910 c900).symm : c900 = (op (op (op c900 (op (op c910 c900) c910)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s4_8) : (op (op (op c900 (op (op c910 c900) c910)) c900) c900) = (op (op (op c900 (op (op c910 c901) c910)) c900) c900))).trans ((s4_5 c900 c910 c901) : (op (op (op c900 (op (op c910 c901) c910)) c900) c900) = c901))
    exact (s4_12 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (op x0 (i2 x1 x0)) x0) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 (i2 x1 x0)) x0) = x1)
  have e13 : ∀ (x0 x2 : M), (op x0 (i2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (i2 h x0)), (e9 x0 h)⟩) (op x0 (i2 (op x2 x0) x0)) x2 (e9 x0 (op x2 x0))
  have e14 : ∀ (x0 x1 : M), (op x0 (i2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e13 x0 x1) : (op x0 (i2 (op x1 x0) x0)) = x1)
  have e19 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((e8 x1 (i2 (op x0 x1) x1)).symm : (i2 (op x0 x1) x1) = (i1 (op x1 (i2 (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e14 x1 x0)) : (i1 (op x1 (i2 (op x0 x1) x1)) x1) = (i1 x0 x1)))
  have e28 : ∀ (x0 x1 x3 : M), (op (op x0 (op (op x1 (op x3 x0)) x1)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op x1 h) x1)) x0), (e6 x0 x1 h)⟩) (op (op x0 (op (op x1 (op x3 x0)) x1)) x0) x3 (e6 x0 x1 (op x3 x0))
  obtain ⟨d1, e29⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 x0) x0)) x1) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) x0)) x1), fun x0 x1 => rfl⟩
  have e31 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e29 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 x0) x0)) x1) x1)).trans ((e6 x1 x0 x0) : (op (op (op x1 (op (op x0 x0) x0)) x1) x1) = x0))
  have e32 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e29 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1)).trans ((e28 x1 (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) = x0))
  have e34 : ∀ (x0 x1 x3 : M), (op x0 (op (op x1 (op (op x3 x0) x0)) x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (op (op x1 h) x1)), (e6 x0 x1 h)⟩) (op x0 (op (op x1 (op (op x3 x0) x0)) x1)) x3 (e6 x0 x1 (op (op x3 x0) x0))
  obtain ⟨d2, e35⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op x1 (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e35 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op x1 (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1)))).trans ((e34 x1 (op (op x0 x1) x1) x0) : (op x1 (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) = x0))
  have e40 : ∀ (x0 x1 x3 : M), (op (op x1 (op (op (op x0 x3) x0) x0)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op x1 h) x1), (e6 x0 x1 h)⟩) (op (op x1 (op (op (op x0 x3) x0) x0)) x1) x3 (e6 x0 x1 (op (op (op x0 x3) x0) x0))
  obtain ⟨d3, e41⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e42 : ∀ (x0 : M), (op (op x0 x0) x0) = (d3 x0) := fun x0 => ((e41 x0).symm : (op (op x0 x0) x0) = (d3 x0))
  have e43 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e41 x1)) : (op (op (op x0 (d3 x1)) x0) x0) = (op (op (op x0 (op (op x1 x1) x1)) x0) x0)).trans ((e6 x0 x1 x1) : (op (op (op x0 (op (op x1 x1) x1)) x0) x0) = x1))
  have e44 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0)) = x1 := fun x0 x1 => (((e41 (op (op (op x0 x1) x0) x0)) : (d3 (op (op (op x0 x1) x0) x0)) = (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))).trans ((e40 x0 (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0)) = x1))
  have e58 : ∀ (x0 x1 : M), (i1 x0 (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d1 x0 x1))) (e31 x0 x1).symm) : (i1 x0 (d1 x0 x1)) = (i1 (op (d1 x0 x1) x1) (d1 x0 x1))).trans ((e8 (d1 x0 x1) x1) : (i1 (op (d1 x0 x1) x1) (d1 x0 x1)) = x1))
  have e89 : ∀ (x0 : M), (d2 (d3 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e42 x0).symm) : (d2 (d3 x0) x0) = (d2 (op (op x0 x0) x0) x0)).trans ((e38 x0 x0) : (d2 (op (op x0 x0) x0) x0) = x0))
  have e93 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h)), (e43 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0))) x2 (e43 x0 (op (op x2 x0) x0))
  have e94 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0))) = x1 := fun x0 x1 => ((e93 x0 x1) : (op x0 (d3 (op (op x1 x0) x0))) = x1)
  have e105 : ∀ (x0 x1 : M), (op x0 (d3 x1)) = (d2 x1 x0) := fun x0 x1 => (((e38 (op x0 (d3 x1)) x0).symm : (op x0 (d3 x1)) = (d2 (op (op (op x0 (d3 x1)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e43 x0 x1)) : (d2 (op (op (op x0 (d3 x1)) x0) x0) x0) = (d2 x1 x0)))
  obtain ⟨d4, e111⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op (op x0 x0) x0) x0) := ⟨fun x0 => (op (op (op x0 x0) x0) x0), fun x0 => rfl⟩
  have e112 : ∀ (x0 : M), (op (d3 x0) x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e42 x0).symm) : (op (d3 x0) x0) = (op (op (op x0 x0) x0) x0)).trans ((e111 x0).symm : (op (op (op x0 x0) x0) x0) = (d4 x0)))
  have e113 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e111 x0)) : (d3 (d4 x0)) = (d3 (op (op (op x0 x0) x0) x0))).trans ((e44 x0 x0) : (d3 (op (op (op x0 x0) x0) x0)) = x0))
  have e116 : ∀ (x0 x1 : M), (d3 (op x0 x1)) = (i2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1))) (e9 x1 x0).symm) : (d3 (op x0 x1)) = (d3 (op (op (op x1 (i2 x0 x1)) x1) x1))).trans ((e44 x1 (i2 x0 x1)) : (d3 (op (op (op x1 (i2 x0 x1)) x1) x1)) = (i2 x0 x1)))
  have e119 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d3 x1) := fun x0 x1 => (((e44 x0 (op (op x0 x1) x0)).symm : (op (op x0 x1) x0) = (d3 (op (op (op x0 (op (op x0 x1) x0)) x0) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e6 x0 x0 x1)) : (d3 (op (op (op x0 (op (op x0 x1) x0)) x0) x0)) = (d3 x1)))
  have e134 : ∀ (x0 : M), (d1 (d4 x0) x0) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e112 x0).symm) : (d1 (d4 x0) x0) = (d1 (op (d3 x0) x0) x0)).trans ((e32 (d3 x0) x0) : (d1 (op (d3 x0) x0) x0) = (d3 x0)))
  have e156 : ∀ (x0 : M), (d2 x0 (d4 x0)) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h (d4 x0))) (e113 x0).symm) : (d2 x0 (d4 x0)) = (d2 (d3 (d4 x0)) (d4 x0))).trans ((e89 (d4 x0)) : (d2 (d3 (d4 x0)) (d4 x0)) = (d4 x0)))
  have e181 : ∀ (x0 : M), (op x0 (d3 (d3 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 (d3 h))) (e42 x0).symm) : (op x0 (d3 (d3 x0))) = (op x0 (d3 (op (op x0 x0) x0)))).trans ((e94 x0 x0) : (op x0 (d3 (op (op x0 x0) x0))) = x0))
  have e194 : ∀ (x0 : M), (i1 x0 x0) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e181 x0).symm) : (i1 x0 x0) = (i1 (op x0 (d3 (d3 x0))) x0)).trans ((e8 x0 (d3 (d3 x0))) : (i1 (op x0 (d3 (d3 x0))) x0) = (d3 (d3 x0))))
  have e244 : ∀ (x0 x1 : M), (i2 (d3 x0) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i2 h x1)) (e119 x1 x0).symm) : (i2 (d3 x0) x1) = (i2 (op (op x1 x0) x1) x1)).trans ((e19 (op x1 x0) x1) : (i2 (op (op x1 x0) x1) x1) = (i1 (op x1 x0) x1))).trans ((e8 x1 x0) : (i1 (op x1 x0) x1) = x0))
  have e250 : ∀ (x0 : M), (d3 x0) = (d4 x0) := fun x0 => (((((e119 (d3 x0) x0).symm : (d3 x0) = (op (op (d3 x0) x0) (d3 x0))).trans ((congrArg (fun (h : M) => (op h (d3 x0))) (e112 x0)) : (op (op (d3 x0) x0) (d3 x0)) = (op (d4 x0) (d3 x0)))).trans ((e105 (d4 x0) x0) : (op (d4 x0) (d3 x0)) = (d2 x0 (d4 x0)))).trans ((e156 x0) : (d2 x0 (d4 x0)) = (d4 x0)))
  have e257 : ∀ (x0 : M), (d4 (d4 x0)) = x0 := fun x0 => (((e250 (d4 x0)).symm : (d4 (d4 x0)) = (d3 (d4 x0))).trans ((e113 x0) : (d3 (d4 x0)) = x0))
  have e259 : ∀ (x0 : M), (d1 x0 (d4 x0)) = x0 := fun x0 => (((((congrArg (fun (h : M) => (d1 h (d4 x0))) (e257 x0).symm) : (d1 x0 (d4 x0)) = (d1 (d4 (d4 x0)) (d4 x0))).trans ((e134 (d4 x0)) : (d1 (d4 (d4 x0)) (d4 x0)) = (d3 (d4 x0)))).trans ((e250 (d4 x0)) : (d3 (d4 x0)) = (d4 (d4 x0)))).trans ((e257 x0) : (d4 (d4 x0)) = x0))
  have e262 : ∀ (x0 x1 : M), (i2 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e250 x0).symm) : (i2 (d4 x0) x1) = (i2 (d3 x0) x1)).trans ((e244 x0 x1) : (i2 (d3 x0) x1) = x0))
  have e277 : ∀ (x0 : M), (d4 x0) = x0 := fun x0 => (((((((e58 x0 (d4 x0)).symm : (d4 x0) = (i1 x0 (d1 x0 (d4 x0)))).trans ((congrArg (fun (h : M) => (i1 x0 h)) (e259 x0)) : (i1 x0 (d1 x0 (d4 x0))) = (i1 x0 x0))).trans ((e194 x0) : (i1 x0 x0) = (d3 (d3 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e250 x0)) : (d3 (d3 x0)) = (d3 (d4 x0)))).trans ((e250 (d4 x0)) : (d3 (d4 x0)) = (d4 (d4 x0)))).trans ((e257 x0) : (d4 (d4 x0)) = x0))
  have e284 : ∀ (x0 x1 : M), (i2 x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e277 x0).symm) : (i2 x0 x1) = (i2 (d4 x0) x1)).trans ((e262 x0 x1) : (i2 (d4 x0) x1) = x0))
  have e285 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e277 x1).symm) : (op x0 x1) = (op x0 (d4 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e250 x1).symm) : (op x0 (d4 x1)) = (op x0 (d3 x1)))).trans ((e105 x0 x1) : (op x0 (d3 x1)) = (d2 x1 x0)))
  have e286 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e285 x1 (i1 x0 x1)).symm : (d2 (i1 x0 x1) x1) = (op x1 (i1 x0 x1))).trans ((e7 x1 x0) : (op x1 (i1 x0 x1)) = x0))
  have e294 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => ((((((e277 (d2 x0 x1)).symm : (d2 x0 x1) = (d4 (d2 x0 x1))).trans ((e250 (d2 x0 x1)).symm : (d4 (d2 x0 x1)) = (d3 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e285 x1 x0).symm) : (d3 (d2 x0 x1)) = (d3 (op x1 x0)))).trans ((e116 x1 x0) : (d3 (op x1 x0)) = (i2 x1 x0))).trans ((e284 x1 x0) : (i2 x1 x0) = x1))
  have e295 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e294 (i1 x1 x0) x0).symm : x0 = (d2 (i1 x1 x0) x0)).trans ((e286 x1 x0) : (d2 (i1 x1 x0) x0) = x1))
  intro ua ub
  exact (e295 ua ua).symm.trans (e295 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x2 x0) x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

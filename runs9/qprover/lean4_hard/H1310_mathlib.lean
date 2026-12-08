import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) (op (op x2 x1) x1)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) (op (op x2 x1) x1)) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x0) (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x0) (op (op x2 x0) x0)) x0)) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op (op (op c900 c910) (op (op c900 c910) c910)) c910))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op (op h (op (op c900 c910) c910)) c910))) s2_4) : (op (op c910 c910) (op (op (op c900 c910) (op (op c900 c910) c910)) c910)) = (op (op c910 c910) (op (op (op c901 c910) (op (op c900 c910) c910)) c910)))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op (op (op c901 c910) (op (op c900 c910) c910)) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x0) (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x0) (op (op x2 x0) x0)) x0)) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) x3) x0) (op (op x2 x0) x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op (op h x0) (op (op x2 x0) x0)) x0), (e4 x0 h x2)⟩) (op (op (op (op (op x0 x0) x3) x0) (op (op x2 x0) x0)) x0) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) (op (op x0 x1) x1)) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) (op (op x0 x1) x1)) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op (op x1 x0) (op (op x1 x0) x0)) x0))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op (op (op x1 x0) (op (op x1 x0) x0)) x0)) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op (op x0 x0) x1) x0) (op (op (op (op x0 x0) x1) x0) x0)) x0)).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op (op (op (op (op x0 x0) x1) x0) (op (op (op (op x0 x0) x1) x0) x0)) x0) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x1) x0) (op (op x2 x0) x0)) x0) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op (op (op x0 x0) x1) x0) (op (op x2 x0) x0)) x0) = x1)
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) (op x3 x0)) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op h x0))) (fun (h : M) => ⟨(op (op h x0) (op (op x2 x0) x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 x0) (op x3 x0)) x0) (op (op x2 x0) x0)) x3 (e4 x0 (op (op x0 x0) (op x3 x0)) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x1 x0)) x0) = x1 := fun x0 x1 => (((e16 (op (op x0 x0) (op x1 x0)) x0) : (d2 (op (op x0 x0) (op x1 x0)) x0) = (op (op (op (op x0 x0) (op x1 x0)) x0) (op (op (op (op x0 x0) (op x1 x0)) x0) x0))).trans ((e15 x0 (op (op x0 x0) (op x1 x0)) x1) : (op (op (op (op x0 x0) (op x1 x0)) x0) (op (op (op (op x0 x0) (op x1 x0)) x0) x0)) = x1))
  have e27 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d1 x1 x0)) := fun x0 x1 => (((e6 (op x0 x0) (d1 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d1 x1 x0))) (e12 x0 x1)) : (i1 (op (op x0 x0) (d1 x1 x0)) (d1 x1 x0)) = (i1 x1 (d1 x1 x0))))
  have e39 : ∀ (x0 x2 : M), (op (op x0 x0) (op (d2 x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op h x0)), (e19 x0 h)⟩) (op (op x0 x0) (op (d2 x2 x0) x0)) x2 (e19 x0 (d2 x2 x0))
  obtain ⟨d3, e40⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x0 x1)) := ⟨fun x0 x1 => (op (op x1 x1) (op x0 x1)), fun x0 x1 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = (d3 x1 x0) := fun x0 x1 => ((e40 x1 x0).symm : (op (op x0 x0) (op x1 x0)) = (d3 x1 x0))
  have e42 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e40 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x0 x1)) x1)).trans ((e19 x1 x0) : (d2 (op (op x1 x1) (op x0 x1)) x1) = x0))
  have e43 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e40 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op x1 x1) (op (d2 x0 x1) x1))).trans ((e39 x1 x0) : (op (op x1 x1) (op (d2 x0 x1) x1)) = x0))
  have e51 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 (i1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e5 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op (i1 x1 x0) x0))).trans ((e41 x0 (i1 x1 x0)) : (op (op x0 x0) (op (i1 x1 x0) x0)) = (d3 (i1 x1 x0) x0)))
  have e55 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e41 x1 x0).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x1 x1) (op x0 x1)) x1)).trans ((e13 x1 (op x0 x1)) : (d1 (op (op x1 x1) (op x0 x1)) x1) = (op x0 x1)))
  have e73 : ∀ (x0 x1 x2 : M), (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e27 x1 x0).symm) : (d1 (op (i1 x0 (d1 x0 x1)) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e13 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  have e130 : ∀ (x0 x1 x3 : M), (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (i1 x0 (d1 x0 x1)) h), (e73 x0 x1 h)⟩) (op (i1 x0 (d1 x0 x1)) (d1 x3 x1)) x3 (e73 x0 x1 (d1 x3 x1))
  obtain ⟨d4, e131⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (i1 x0 (d1 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e132 : ∀ (x0 x1 : M), (op (i1 x0 (d1 x0 x1)) x0) = (d4 x0 x1) := fun x0 x1 => ((e131 x0 x1).symm : (op (i1 x0 (d1 x0 x1)) x0) = (d4 x0 x1))
  have e134 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e131 (d1 x0 x1) x1) : (d4 (d1 x0 x1) x1) = (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1))).trans ((e130 (d1 x0 x1) x1 x0) : (op (i1 (d1 x0 x1) (d1 (d1 x0 x1) x1)) (d1 x0 x1)) = x0))
  have e148 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e55 x0 x1).symm) : (d4 (op x0 x1) x1) = (d4 (d1 (d3 x0 x1) x1) x1)).trans ((e134 (d3 x0 x1) x1) : (d4 (d1 (d3 x0 x1) x1) x1) = (d3 x0 x1)))
  have e152 : ∀ (x0 x1 : M), (d3 (i1 x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => ((((e51 x1 x0).symm : (d3 (i1 x0 x1) x1) = (op (op x1 x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e27 x1 x0)) : (op (op x1 x1) x0) = (op (i1 x0 (d1 x0 x1)) x0))).trans ((e132 x0 x1) : (op (i1 x0 (d1 x0 x1)) x0) = (d4 x0 x1)))
  have e273 : ∀ (x0 x1 x2 : M), (op (op (op (d4 x0 x1) x1) (op (op x2 x1) x1)) x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op h x1) (op (op x2 x1) x1)) x1)) (e152 x0 x1).symm) : (op (op (op (d4 x0 x1) x1) (op (op x2 x1) x1)) x1) = (op (op (op (d3 (i1 x0 x1) x1) x1) (op (op x2 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (op (op (op h x1) (op (op x2 x1) x1)) x1)) (e51 x1 x0).symm) : (op (op (op (d3 (i1 x0 x1) x1) x1) (op (op x2 x1) x1)) x1) = (op (op (op (op (op x1 x1) x0) x1) (op (op x2 x1) x1)) x1))).trans ((e14 x1 x0 x2) : (op (op (op (op (op x1 x1) x0) x1) (op (op x2 x1) x1)) x1) = x0))
  have e274 : ∀ (x1 x2 x3 : M), (op (op (d4 (op x3 x1) x1) x1) (op (op x2 x1) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (d4 h x1) x1) (op (op x2 x1) x1)), (e273 h x1 x2)⟩) (op (op (d4 (op x3 x1) x1) x1) (op (op x2 x1) x1)) x3 (e273 (op x3 x1) x1 x2)
  obtain ⟨d5, e275⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e277 : ∀ (x0 x1 : M), (op (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e275 x0 x1)) : (op (d5 x0 x1) x1) = (op (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)) x1)).trans ((e273 x0 x1 x0) : (op (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)) x1) = x0))
  have e278 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = x0 := fun x0 x1 => (((e275 (op x0 x1) x1) : (d5 (op x0 x1) x1) = (op (op (d4 (op x0 x1) x1) x1) (op (op (op x0 x1) x1) x1))).trans ((e274 x1 (op x0 x1) x0) : (op (op (d4 (op x0 x1) x1) x1) (op (op (op x0 x1) x1) x1)) = x0))
  have e282 : ∀ (x1 x2 x3 : M), (d4 (op (op (op x3 x1) (op (op x2 x1) x1)) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op (op h x1) (op (op x2 x1) x1)) x1)) (fun (h : M) => ⟨(d4 h x1), (e273 h x1 x2)⟩) (d4 (op (op (op x3 x1) (op (op x2 x1) x1)) x1) x1) x3 (e273 (op (op (op x3 x1) (op (op x2 x1) x1)) x1) x1 x2)
  have e283 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) (op (op x2 x1) x1)) x1) = x0 := fun x0 x1 x2 => (((e148 (op (op x0 x1) (op (op x2 x1) x1)) x1).symm : (d3 (op (op x0 x1) (op (op x2 x1) x1)) x1) = (d4 (op (op (op x0 x1) (op (op x2 x1) x1)) x1) x1)).trans ((e282 x1 x2 x0) : (d4 (op (op (op x0 x1) (op (op x2 x1) x1)) x1) x1) = x0))
  have e303 : ∀ (x0 x1 : M), (i1 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e277 x0 x1).symm) : (i1 x0 x1) = (i1 (op (d5 x0 x1) x1) x1)).trans ((e6 (d5 x0 x1) x1) : (i1 (op (d5 x0 x1) x1) x1) = (d5 x0 x1)))
  have e451 : ∀ (x0 x1 : M), (d3 (d3 (op x0 x1) x1) x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d3 (d3 h x1) x1)) (e278 (op x0 x1) x1).symm) : (d3 (d3 (op x0 x1) x1) x1) = (d3 (d3 (d5 (op (op x0 x1) x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 (d3 h x1) x1)) (e303 (op (op x0 x1) x1) x1).symm) : (d3 (d3 (d5 (op (op x0 x1) x1) x1) x1) x1) = (d3 (d3 (i1 (op (op x0 x1) x1) x1) x1) x1))).trans ((congrArg (fun (h : M) => (d3 h x1)) (e51 x1 (op (op x0 x1) x1)).symm) : (d3 (d3 (i1 (op (op x0 x1) x1) x1) x1) x1) = (d3 (op (op x1 x1) (op (op x0 x1) x1)) x1))).trans ((e283 x1 x1 x0) : (d3 (op (op x1 x1) (op (op x0 x1) x1)) x1) = x1))
  have e540 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d3 h x1) x1)) (e273 x0 x1 x0).symm) : (d3 (d3 x0 x1) x1) = (d3 (d3 (op (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)) x1) x1) x1)).trans ((e451 (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)) x1) : (d3 (d3 (op (op (op (d4 x0 x1) x1) (op (op x0 x1) x1)) x1) x1) x1) = x1))
  have e549 : ∀ (x0 x1 : M), (d3 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e43 x0 x1).symm) : (d3 x0 x1) = (d3 (d3 (d2 x0 x1) x1) x1)).trans ((e540 (d2 x0 x1) x1) : (d3 (d3 (d2 x0 x1) x1) x1) = x1))
  have e556 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e549 x1 x0).symm) : (d2 x0 x0) = (d2 (d3 x1 x0) x0)).trans ((e42 x1 x0) : (d2 (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e556 ua ua).symm.trans (e556 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) (op (op x2 x1) x1)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

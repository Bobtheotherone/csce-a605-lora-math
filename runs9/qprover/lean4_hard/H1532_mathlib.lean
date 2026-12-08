import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 (op x1 x1)) x0)) x2)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 (op x1 x1)) x0)) x2)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c910 c910)) c900) = (op (op c901 (op c910 c910)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 (op x0 x0)) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 (op x0 x0)) x1)) x2)) x2) = x1)
    have s2_4 : (op (op c900 (op c910 c910)) c900) = (op (op c901 (op c910 c910)) c901) := (hyp : (op (op c900 (op c910 c910)) c900) = (op (op c901 (op c910 c910)) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c910 (op (op c900 (op c910 c910)) c900)) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 h) c900)) c900)) s2_4) : (op (op c910 (op (op c910 (op (op c900 (op c910 c910)) c900)) c900)) c900) = (op (op c910 (op (op c910 (op (op c901 (op c910 c910)) c901)) c900)) c900))).trans ((s2_3 c910 c901 c900) : (op (op c910 (op (op c910 (op (op c901 (op c910 c910)) c901)) c900)) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x1 x1)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x1 x1)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x1)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x1 x1)) x0) x1) x0 (e2 x1 (op (op x0 (op x1 x1)) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 (op x0 x0)) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 (op x0 x0)) x1)) x2)) x2) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1)) = x0)
    have s4_8 : (op (op c910 c900) c910) = (op (op c910 c901) c910) := (hyp : (op (op c910 c900) c910) = (op (op c910 c901) c910))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x2) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x2)) (s4_6 x1 x0).symm) : (op (op x0 (op (op x0 x1) x2)) x2) = (op (op x0 (op (op x0 (op (op (i1 x1 x0) (op x0 x0)) (i1 x1 x0))) x2)) x2)).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op (op (i1 x1 x0) (op x0 x0)) (i1 x1 x0))) x2)) x2) = (i1 x1 x0)))
    have s4_13 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_10 c910 c900 c910).symm : (i1 c900 c910) = (op (op c910 (op (op c910 c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s4_8) : (op (op c910 (op (op c910 c900) c910)) c910) = (op (op c910 (op (op c910 c901) c910)) c910))).trans ((s4_10 c910 c901 c910) : (op (op c910 (op (op c910 c901) c910)) c910) = (i1 c901 c910)))
    have s4_19 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (op (i1 c900 c910) (op c910 c910)) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c910)) (i1 c900 c910))) s4_13) : (op (op (i1 c900 c910) (op c910 c910)) (i1 c900 c910)) = (op (op (i1 c901 c910) (op c910 c910)) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) (op c910 c910)) h)) s4_13) : (op (op (i1 c901 c910) (op c910 c910)) (i1 c900 c910)) = (op (op (i1 c901 c910) (op c910 c910)) (i1 c901 c910)))).trans ((s4_6 c901 c910) : (op (op (i1 c901 c910) (op c910 c910)) (i1 c901 c910)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x1 x0) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x1 x0) x1) x1) x0 (e4 x1 (op (op x1 x0) x1))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 (op x0 x0)) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 (op x0 x0)) x1)) x2)) x2) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x1)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x1 x1)) x0) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op (op x0 x1) x0) x0) = x1)
  have e17 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 x1)) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h (op x1 x1)) h), (e8 h x1)⟩) (op (op (i1 x2 x1) (op x1 x1)) (i1 x2 x1)) x2 (e8 (i1 x2 x1) x1)
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (op x0 (op x1 x1)) x0) = (d1 x0 x1))
  have e20 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e18 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x0 (op x1 x1)) x0) x1)).trans ((e8 x0 x1) : (i1 (op (op x0 (op x1 x1)) x0) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e18 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1))).trans ((e17 x1 x0) : (op (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1)) = x0))
  have e27 : ∀ (x0 x1 : M), (op x0 x0) = (i2 (d1 x1 x0) x1) := fun x0 x1 => (((e10 x1 (op x0 x0)).symm : (op x0 x0) = (i2 (op (op x1 (op x0 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e19 x1 x0)) : (i2 (op (op x1 (op x0 x0)) x1) x1) = (i2 (d1 x1 x0) x1)))
  have e360 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (d1 x1 x0)) x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x2)) (e19 x1 x0).symm) : (op (op x0 (op (op x0 (d1 x1 x0)) x2)) x2) = (op (op x0 (op (op x0 (op (op x1 (op x0 x0)) x1)) x2)) x2)).trans ((e6 x0 x1 x2) : (op (op x0 (op (op x0 (op (op x1 (op x0 x0)) x1)) x2)) x2) = x1))
  have e361 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 (d1 (op x3 x2) x0)) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (op (op x0 (d1 h x0)) x2)), (e360 x0 h x2)⟩) (op x0 (op (op x0 (d1 (op x3 x2) x0)) x2)) x3 (e360 x0 (op x3 x2) x2)
  obtain ⟨d2, e362⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 (d1 x0 x0)) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 (d1 x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e364 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e362 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x0 (op (op x0 (d1 x0 x0)) x1)) x1)).trans ((e360 x0 x0 x1) : (op (op x0 (op (op x0 (d1 x0 x0)) x1)) x1) = x0))
  have e365 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e362 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x0 x1) (op (op (op x0 x1) (d1 (op x0 x1) (op x0 x1))) x1))).trans ((e361 (op x0 x1) x1 x0) : (op (op x0 x1) (op (op (op x0 x1) (d1 (op x0 x1) (op x0 x1))) x1)) = x0))
  have e367 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op (op x0 x3) x2) x0)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x2)) (fun (h : M) => ⟨(op (op x0 (d1 h x0)) x2), (e360 x0 h x2)⟩) (op (op x0 (d1 (op (op x0 x3) x2) x0)) x2) x3 (e360 x0 (op (op x0 x3) x2) x2)
  obtain ⟨d3, e368⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x1 (d1 x0 x1)) x2) := ⟨fun x0 x1 x2 => (op (op x1 (d1 x0 x1)) x2), fun x0 x1 x2 => rfl⟩
  have e369 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0)) x2) = (d3 x1 x0 x2) := fun x0 x1 x2 => ((e368 x1 x0 x2).symm : (op (op x0 (d1 x1 x0)) x2) = (d3 x1 x0 x2))
  have e370 : ∀ (x0 x1 x2 : M), (op (op x0 (d3 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e368 x1 x0 x2)) : (op (op x0 (d3 x1 x0 x2)) x2) = (op (op x0 (op (op x0 (d1 x1 x0)) x2)) x2)).trans ((e360 x0 x1 x2) : (op (op x0 (op (op x0 (d1 x1 x0)) x2)) x2) = x1))
  have e371 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) x2) x0 x2) = x1 := fun x0 x1 x2 => (((e368 (op (op x0 x1) x2) x0 x2) : (d3 (op (op x0 x1) x2) x0 x2) = (op (op x0 (d1 (op (op x0 x1) x2) x0)) x2)).trans ((e367 x0 x2 x1) : (op (op x0 (d1 (op (op x0 x1) x2) x0)) x2) = x1))
  have e373 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x0 (op x3 x2)) x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op h x2)) x2)) (fun (h : M) => ⟨(op x0 (d1 h x0)), (e360 x0 h x2)⟩) (op x0 (d1 (op (op x0 (op x3 x2)) x2) x0)) x3 (e360 x0 (op (op x0 (op x3 x2)) x2) x2)
  have e374 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x0 (op x1 x2)) x2) x0)) = x1 := fun x0 x1 x2 => ((e373 x0 x2 x1) : (op x0 (d1 (op (op x0 (op x1 x2)) x2) x0)) = x1)
  have e445 : ∀ (x0 x2 x3 : M), (op x0 (d3 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (d3 h x0 x2)), (e370 x0 h x2)⟩) (op x0 (d3 (op x3 x2) x0 x2)) x3 (e370 x0 (op x3 x2) x2)
  have e446 : ∀ (x0 x1 x2 : M), (op x0 (d3 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e445 x0 x2 x1) : (op x0 (d3 (op x1 x2) x0 x2)) = x1)
  have e449 : ∀ (x0 x1 : M), (d3 x0 x1 x1) = (i2 x0 x1) := fun x0 x1 => (((e10 x1 (d3 x0 x1 x1)).symm : (d3 x0 x1 x1) = (i2 (op (op x1 (d3 x0 x1 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e370 x1 x0 x1)) : (i2 (op (op x1 (d3 x0 x1 x1)) x1) x1) = (i2 x0 x1)))
  have e513 : ∀ (x0 x1 : M), (i2 (d3 x0 x1 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e369 x1 x0 x1).symm) : (i2 (d3 x0 x1 x1) x1) = (i2 (op (op x1 (d1 x0 x1)) x1) x1)).trans ((e10 x1 (d1 x0 x1)) : (i2 (op (op x1 (d1 x0 x1)) x1) x1) = (d1 x0 x1)))
  have e572 : ∀ (x0 x1 x2 : M), (d2 x0 (d3 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d3 (op x0 x1) x2 x1))) (e446 x2 x0 x1).symm) : (d2 x0 (d3 (op x0 x1) x2 x1)) = (d2 (op x2 (d3 (op x0 x1) x2 x1)) (d3 (op x0 x1) x2 x1))).trans ((e365 x2 (d3 (op x0 x1) x2 x1)) : (d2 (op x2 (d3 (op x0 x1) x2 x1)) (d3 (op x0 x1) x2 x1)) = x2))
  have e589 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x0 (d1 x3 x0)) x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (d1 h x0))) (fun (h : M) => ⟨(op (op x0 (op h x2)) x2), (e374 x0 h x2)⟩) (op (op x0 (op (op x0 (d1 x3 x0)) x2)) x2) x3 (e374 x0 (op x0 (d1 x3 x0)) x2)
  obtain ⟨d4, e590⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e591 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x1) = (d4 x1 x0) := fun x0 x1 => ((e590 x1 x0).symm : (op (op x0 (op x1 x1)) x1) = (d4 x1 x0))
  have e592 : ∀ (x0 x1 : M), (op x0 (d1 (d4 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 h x0))) (e590 x1 x0)) : (op x0 (d1 (d4 x1 x0) x0)) = (op x0 (d1 (op (op x0 (op x1 x1)) x1) x0))).trans ((e374 x0 x1 x1) : (op x0 (d1 (op (op x0 (op x1 x1)) x1) x0)) = x1))
  have e593 : ∀ (x0 x1 : M), (d4 (op x0 (d1 x1 x0)) x0) = x1 := fun x0 x1 => (((e590 (op x0 (d1 x1 x0)) x0) : (d4 (op x0 (d1 x1 x0)) x0) = (op (op x0 (op (op x0 (d1 x1 x0)) (op x0 (d1 x1 x0)))) (op x0 (d1 x1 x0)))).trans ((e589 x0 (op x0 (d1 x1 x0)) x1) : (op (op x0 (op (op x0 (d1 x1 x0)) (op x0 (d1 x1 x0)))) (op x0 (d1 x1 x0))) = x1))
  have e661 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 x1) x1 x2) = (op x0 x2) := fun x0 x1 x2 => (((e369 x1 (d4 x0 x1) x2).symm : (d3 (d4 x0 x1) x1 x2) = (op (op x1 (d1 (d4 x0 x1) x1)) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e592 x1 x0)) : (op (op x1 (d1 (d4 x0 x1) x1)) x2) = (op x0 x2)))
  have e665 : ∀ (x0 x1 : M), (d4 (op x0 x1) x0) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (op x0 h) x0)) (e21 x1 x0).symm) : (d4 (op x0 x1) x0) = (d4 (op x0 (d1 (i1 x1 x0) x0)) x0)).trans ((e593 x0 (i1 x1 x0)) : (d4 (op x0 (d1 (i1 x1 x0) x0)) x0) = (i1 x1 x0)))
  have e672 : ∀ (x0 : M), (d1 x0 x0) = (d4 x0 x0) := fun x0 => (((e19 x0 x0).symm : (d1 x0 x0) = (op (op x0 (op x0 x0)) x0)).trans ((e591 x0 x0) : (op (op x0 (op x0 x0)) x0) = (d4 x0 x0)))
  have e967 : ∀ (x0 x1 : M), (i2 (i2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e449 x0 x1).symm) : (i2 (i2 x0 x1) x1) = (i2 (d3 x0 x1 x1) x1)).trans ((e513 x0 x1) : (i2 (d3 x0 x1 x1) x1) = (d1 x0 x1)))
  obtain ⟨d5, e986⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d3 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e987 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = (d5 x1 x0) := fun x0 x1 => (((e449 (op x0 x1) x1).symm : (i2 (op x0 x1) x1) = (d3 (op x0 x1) x1 x1)).trans ((e986 x1 x0).symm : (d3 (op x0 x1) x1 x1) = (d5 x1 x0)))
  have e988 : ∀ (x0 x1 : M), (d2 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e986 x1 x0)) : (d2 x0 (d5 x1 x0)) = (d2 x0 (d3 (op x0 x1) x1 x1))).trans ((e572 x0 x1 x1) : (d2 x0 (d3 (op x0 x1) x1 x1)) = x1))
  have e1018 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e988 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d2 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e364 x1 (d5 x0 x1)) : (op (d2 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e1053 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (d5 (op x1 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1 (d5 (op x1 x2) x0))) (e1018 (op x1 x2) x0).symm) : (d3 x0 x1 (d5 (op x1 x2) x0)) = (d3 (op (op x1 x2) (d5 (op x1 x2) x0)) x1 (d5 (op x1 x2) x0))).trans ((e371 x1 x2 (d5 (op x1 x2) x0)) : (d3 (op (op x1 x2) (d5 (op x1 x2) x0)) x1 (d5 (op x1 x2) x0)) = x2))
  have e1101 : ∀ (x0 x1 : M), (i2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e449 (d4 x0 x1) x1).symm : (i2 (d4 x0 x1) x1) = (d3 (d4 x0 x1) x1 x1)).trans ((e661 x0 x1 x1) : (d3 (d4 x0 x1) x1 x1) = (op x0 x1)))
  have e1155 : ∀ (x0 x1 x2 : M), (op x0 (d5 (op x1 x2) (d4 x0 x1))) = x2 := fun x0 x1 x2 => (((e661 x0 x1 (d5 (op x1 x2) (d4 x0 x1))).symm : (op x0 (d5 (op x1 x2) (d4 x0 x1))) = (d3 (d4 x0 x1) x1 (d5 (op x1 x2) (d4 x0 x1)))).trans ((e1053 (d4 x0 x1) x1 x2) : (d3 (d4 x0 x1) x1 (d5 (op x1 x2) (d4 x0 x1))) = x2))
  have e1789 : ∀ (x0 x1 : M), (i1 x0 x1) = x0 := fun x0 x1 => ((((e665 x1 x0).symm : (i1 x0 x1) = (d4 (op x1 x0) x1)).trans ((e1018 (op x1 x0) (d4 (op x1 x0) x1)).symm : (d4 (op x1 x0) x1) = (op (op x1 x0) (d5 (op x1 x0) (d4 (op x1 x0) x1))))).trans ((e1155 (op x1 x0) x1 x0) : (op (op x1 x0) (d5 (op x1 x0) (d4 (op x1 x0) x1))) = x0))
  have e1810 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e1789 (d1 x0 x1) x1).symm : (d1 x0 x1) = (i1 (d1 x0 x1) x1)).trans ((e20 x0 x1) : (i1 (d1 x0 x1) x1) = x0))
  have e1811 : ∀ (x0 : M), (d4 x0 x0) = x0 := fun x0 => (((e672 x0).symm : (d4 x0 x0) = (d1 x0 x0)).trans ((e1810 x0 x0) : (d1 x0 x0) = x0))
  have e1813 : ∀ (x0 : M), (op x0 x0) = (i2 x0 x0) := fun x0 => (((e1101 x0 x0).symm : (op x0 x0) = (i2 (d4 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e1811 x0)) : (i2 (d4 x0 x0) x0) = (i2 x0 x0)))
  have e1819 : ∀ (x0 : M), (d5 x0 x0) = x0 := fun x0 => (((((e987 x0 x0).symm : (d5 x0 x0) = (i2 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e1813 x0)) : (i2 (op x0 x0) x0) = (i2 (i2 x0 x0) x0))).trans ((e967 x0 x0) : (i2 (i2 x0 x0) x0) = (d1 x0 x0))).trans ((e1810 x0 x0) : (d1 x0 x0) = x0))
  have e1829 : ∀ (x0 : M), (i2 x0 x0) = x0 := fun x0 => ((((e1813 x0).symm : (i2 x0 x0) = (op x0 x0)).trans ((congrArg (fun (h : M) => (op x0 h)) (e1819 x0).symm) : (op x0 x0) = (op x0 (d5 x0 x0)))).trans ((e1018 x0 x0) : (op x0 (d5 x0 x0)) = x0))
  have e1855 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((((e1829 x0).symm : x0 = (i2 x0 x0)).trans ((e1813 x0).symm : (i2 x0 x0) = (op x0 x0))).trans ((e27 x0 x1) : (op x0 x0) = (i2 (d1 x1 x0) x1))).trans ((congrArg (fun (h : M) => (i2 h x1)) (e1810 x1 x0)) : (i2 (d1 x1 x0) x1) = (i2 x1 x1))).trans ((e1829 x1) : (i2 x1 x1) = x1))
  intro ua ub
  exact (e1855 ua ua).symm.trans (e1855 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 (op x1 x1)) x0)) x2)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

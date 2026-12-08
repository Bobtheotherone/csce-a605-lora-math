import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 x1) x0)) x2)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 x1) x0)) x2)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2) = x1)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c910 (op (op c900 c910) c900)) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 h) c900)) c900)) s2_4) : (op (op c910 (op (op c910 (op (op c900 c910) c900)) c900)) c900) = (op (op c910 (op (op c910 (op (op c901 c910) c901)) c900)) c900))).trans ((s2_3 c910 c901 c900) : (op (op c910 (op (op c910 (op (op c901 c910) c901)) c900)) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s4_8 : (op (op c910 c900) c910) = (op (op c910 c901) c910) := (hyp : (op (op c910 c900) c910) = (op (op c910 c901) c910))
    have s4_14 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x2) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) x2)) x2)) (s4_6 x1 x0).symm) : (op (op x0 (op (op x0 x1) x2)) x2) = (op (op x0 (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x2)) x2)).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x2)) x2) = (i1 x1 x0)))
    have s4_43 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_14 c910 c900 c910).symm : (i1 c900 c910) = (op (op c910 (op (op c910 c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s4_8) : (op (op c910 (op (op c910 c900) c910)) c910) = (op (op c910 (op (op c910 c901) c910)) c910))).trans ((s4_14 c910 c901 c910) : (op (op c910 (op (op c910 c901) c910)) c910) = (i1 c901 c910)))
    have s4_50 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (op (i1 c900 c910) c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (i1 c900 c910))) s4_43) : (op (op (i1 c900 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) c910) h)) s4_43) : (op (op (i1 c901 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c901 c910)))).trans ((s4_6 c901 c910) : (op (op (i1 c901 c910) c910) (i1 c901 c910)) = c901))
    exact (s4_50 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2) = x1)
  have e7 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e9 : ∀ (x0 x1 : M), (op (op x0 (i2 x1 x0)) x0) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 (i2 x1 x0)) x0) = x1)
  have e15 : ∀ (x0 x1 : M), (i1 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i2 x0 x1))) (e9 x1 x0).symm) : (i1 x0 (i2 x0 x1)) = (i1 (op (op x1 (i2 x0 x1)) x1) (i2 x0 x1))).trans ((e8 x1 (i2 x0 x1)) : (i1 (op (op x1 (i2 x0 x1)) x1) (i2 x0 x1)) = x1))
  have e20 : ∀ (x0 x2 : M), (i2 x0 (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(i2 x0 h), (e15 x0 h)⟩) (i2 x0 (i1 x0 x2)) x2 (e15 x0 (i1 x0 x2))
  have e21 : ∀ (x0 x1 : M), (i2 x0 (i1 x0 x1)) = x1 := fun x0 x1 => ((e20 x0 x1) : (i2 x0 (i1 x0 x1)) = x1)
  have e26 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 (op (op (op x3 x2) x0) (op x3 x2))) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (op (op x0 (op (op h x0) h)) x2)), (e6 x0 h x2)⟩) (op x0 (op (op x0 (op (op (op x3 x2) x0) (op x3 x2))) x2)) x3 (e6 x0 (op x3 x2) x2)
  obtain ⟨d1, e27⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x0 (op (op x0 x0) x0)) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 (op (op x0 x0) x0)) x1)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e27 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x0 (op (op x0 (op (op x0 x0) x0)) x1)) x1)).trans ((e6 x0 x0 x1) : (op (op x0 (op (op x0 (op (op x0 x0) x0)) x1)) x1) = x0))
  have e30 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e27 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x0 x1) (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1))).trans ((e26 (op x0 x1) x1 x0) : (op (op x0 x1) (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1)) = x0))
  have e32 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op (op x0 x3) x2) x0) (op (op x0 x3) x2))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x2)) (fun (h : M) => ⟨(op (op x0 (op (op h x0) h)) x2), (e6 x0 h x2)⟩) (op (op x0 (op (op (op (op x0 x3) x2) x0) (op (op x0 x3) x2))) x2) x3 (e6 x0 (op (op x0 x3) x2) x2)
  obtain ⟨d2, e33⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 (op (op x0 x1) x0)) x2) := ⟨fun x0 x1 x2 => (op (op x1 (op (op x0 x1) x0)) x2), fun x0 x1 x2 => rfl⟩
  have e35 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e33 x1 x0 x2)) : (op (op x0 (d2 x1 x0 x2)) x2) = (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2)).trans ((e6 x0 x1 x2) : (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2) = x1))
  have e36 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x2) x0 x2) = x1 := fun x0 x1 x2 => (((e33 (op (op x0 x1) x2) x0 x2) : (d2 (op (op x0 x1) x2) x0 x2) = (op (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x0 x1) x2))) x2)).trans ((e32 x0 x2 x1) : (op (op x0 (op (op (op (op x0 x1) x2) x0) (op (op x0 x1) x2))) x2) = x1))
  have e38 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x0 (op x3 x2)) x2) x0) (op (op x0 (op x3 x2)) x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op h x2)) x2)) (fun (h : M) => ⟨(op x0 (op (op h x0) h)), (e6 x0 h x2)⟩) (op x0 (op (op (op (op x0 (op x3 x2)) x2) x0) (op (op x0 (op x3 x2)) x2))) x3 (e6 x0 (op (op x0 (op x3 x2)) x2) x2)
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x1)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op x0 (op (op x1 x0) x1)) = (d3 x1 x0))
  have e41 : ∀ (x0 x1 x2 : M), (op (op x0 (op (d3 x1 x0) x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x2)) (e39 x1 x0)) : (op (op x0 (op (d3 x1 x0) x2)) x2) = (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2)).trans ((e6 x0 x1 x2) : (op (op x0 (op (op x0 (op (op x1 x0) x1)) x2)) x2) = x1))
  have e42 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x1 x2)) x2) x0) = x1 := fun x0 x1 x2 => (((e39 (op (op x0 (op x1 x2)) x2) x0) : (d3 (op (op x0 (op x1 x2)) x2) x0) = (op x0 (op (op (op (op x0 (op x1 x2)) x2) x0) (op (op x0 (op x1 x2)) x2)))).trans ((e38 x0 x2 x1) : (op x0 (op (op (op (op x0 (op x1 x2)) x2) x0) (op (op x0 (op x1 x2)) x2))) = x1))
  have e68 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (d2 h x0 x2)), (e35 x0 h x2)⟩) (op x0 (d2 (op x3 x2) x0 x2)) x3 (e35 x0 (op x3 x2) x2)
  have e69 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e68 x0 x2 x1) : (op x0 (d2 (op x1 x2) x0 x2)) = x1)
  have e102 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) x2) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((e36 x1 (op (d3 x0 x1) x2) x2).symm : (op (d3 x0 x1) x2) = (d2 (op (op x1 (op (d3 x0 x1) x2)) x2) x1 x2)).trans ((congrArg (fun (h : M) => (d2 h x1 x2)) (e41 x1 x0 x2)) : (d2 (op (op x1 (op (d3 x0 x1) x2)) x2) x1 x2) = (d2 x0 x1 x2)))
  have e104 : ∀ (x0 x2 x3 : M), (op (op x0 (op (d3 x3 x0) x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op x0 (op h x2)) x2), (e42 x0 h x2)⟩) (op (op x0 (op (d3 x3 x0) x2)) x2) x3 (e42 x0 (d3 x3 x0) x2)
  obtain ⟨d4, e105⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 (op x0 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) x0), fun x0 x1 => rfl⟩
  have e108 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e105 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op x1 (op (d3 x0 x1) (d3 x0 x1))) (d3 x0 x1))).trans ((e104 x1 (d3 x0 x1) x0) : (op (op x1 (op (d3 x0 x1) (d3 x0 x1))) (d3 x0 x1)) = x0))
  have e131 : ∀ (x0 x1 : M), (d3 (i1 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e40 x1 (i1 x0 x1)).symm : (d3 (i1 x0 x1) x1) = (op x1 (op (op (i1 x0 x1) x1) (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e7 x0 x1)) : (op x1 (op (op (i1 x0 x1) x1) (i1 x0 x1))) = (op x1 x0)))
  have e166 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x2 x1))) (e69 x2 x0 x1).symm) : (d1 x0 (d2 (op x0 x1) x2 x1)) = (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1))).trans ((e30 x2 (d2 (op x0 x1) x2 x1)) : (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1)) = x2))
  have e272 : ∀ (x0 x1 : M), (d4 (op x0 x1) x0) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e131 x1 x0).symm) : (d4 (op x0 x1) x0) = (d4 (d3 (i1 x1 x0) x0) x0)).trans ((e108 (i1 x1 x0) x0) : (d4 (d3 (i1 x1 x0) x0) x0) = (i1 x1 x0)))
  have e360 : ∀ (x0 x1 x3 : M), (d2 (op x0 x1) (d1 x0 x3) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d2 (op x0 x1) h x1), (e166 x0 x1 h)⟩) (d2 (op x0 x1) (d1 x0 x3) x1) x3 (e166 x0 x1 (d1 x0 x3))
  obtain ⟨d5, e361⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e363 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e361 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d2 (op x0 x1) x1 x1))).trans ((e166 x0 x1 x1) : (d1 x0 (d2 (op x0 x1) x1 x1)) = x1))
  have e364 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e361 (d1 x0 x1) x0) : (d5 (d1 x0 x1) x0) = (d2 (op x0 (d1 x0 x1)) (d1 x0 x1) (d1 x0 x1))).trans ((e360 x0 (d1 x0 x1) x1) : (d2 (op x0 (d1 x0 x1)) (d1 x0 x1) (d1 x0 x1)) = x1))
  have e372 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e363 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e29 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e392 : ∀ (x0 x1 : M), (i1 (d5 x0 x1) x0) = (d4 x1 x0) := fun x0 x1 => (((e272 x0 (d5 x0 x1)).symm : (i1 (d5 x0 x1) x0) = (d4 (op x0 (d5 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e372 x0 x1)) : (d4 (op x0 (d5 x0 x1)) x0) = (d4 x1 x0)))
  have e394 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (d5 (d3 x0 x1) x2)) = x2 := fun x0 x1 x2 => (((e102 x0 x1 (d5 (d3 x0 x1) x2)).symm : (d2 x0 x1 (d5 (d3 x0 x1) x2)) = (op (d3 x0 x1) (d5 (d3 x0 x1) x2))).trans ((e372 (d3 x0 x1) x2) : (op (d3 x0 x1) (d5 (d3 x0 x1) x2)) = x2))
  have e395 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x2 (d5 x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (d2 h x2 (d5 x0 x1)))) (e372 x0 x1).symm) : (d1 x0 (d2 x1 x2 (d5 x0 x1))) = (d1 x0 (d2 (op x0 (d5 x0 x1)) x2 (d5 x0 x1)))).trans ((e166 x0 (d5 x0 x1) x2) : (d1 x0 (d2 (op x0 (d5 x0 x1)) x2 (d5 x0 x1))) = x2))
  have e416 : ∀ (x0 x1 : M), (i2 (d5 x0 x1) (d4 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (d5 x0 x1) h)) (e392 x0 x1).symm) : (i2 (d5 x0 x1) (d4 x1 x0)) = (i2 (d5 x0 x1) (i1 (d5 x0 x1) x0))).trans ((e21 (d5 x0 x1) x0) : (i2 (d5 x0 x1) (i1 (d5 x0 x1) x0)) = x0))
  have e487 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d3 x0 x1) h)) (e394 x0 x1 x0).symm) : (d1 (d3 x0 x1) x0) = (d1 (d3 x0 x1) (d2 x0 x1 (d5 (d3 x0 x1) x0)))).trans ((e395 (d3 x0 x1) x0 x1) : (d1 (d3 x0 x1) (d2 x0 x1 (d5 (d3 x0 x1) x0))) = x1))
  have e496 : ∀ (x0 x1 : M), (d5 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (d3 x1 x0))) (e487 x1 x0).symm) : (d5 x0 (d3 x1 x0)) = (d5 (d1 (d3 x1 x0) x1) (d3 x1 x0))).trans ((e364 (d3 x1 x0) x1) : (d5 (d1 (d3 x1 x0) x1) (d3 x1 x0)) = x1))
  have e525 : ∀ (x0 x1 : M), (i2 x0 x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i2 x0 h)) (e108 x0 x1).symm) : (i2 x0 x0) = (i2 x0 (d4 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i2 h (d4 (d3 x0 x1) x1))) (e496 x1 x0).symm) : (i2 x0 (d4 (d3 x0 x1) x1)) = (i2 (d5 x1 (d3 x0 x1)) (d4 (d3 x0 x1) x1)))).trans ((e416 x1 (d3 x0 x1)) : (i2 (d5 x1 (d3 x0 x1)) (d4 (d3 x0 x1) x1)) = x1))
  intro ua ub
  exact (e525 ua ua).symm.trans (e525 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x0 x1) x0)) x2)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

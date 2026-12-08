import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x0))) (op x1 (op (op x1 x1) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x0))) (op x1 (op (op x1 x1) x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x2))) (op x0 (op (op x0 x0) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x2))) (op x0 (op (op x0 x0) x2))) x0) = x2)
    have s2_4 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s2_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 (op (op x0 x0) x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) (op x0 (op (op x0 x0) x2))) x0)) (s2_3 x2 x0 x1).symm) : (op (op (op x0 (op x0 x1)) (op x0 (op (op x0 x0) x2))) x0) = (op (op (op x0 (op x0 (op (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2))) (op x0 (op (op x0 x0) x2))) x0)).trans ((s2_3 x0 (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2) : (op (op (op x0 (op x0 (op (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2))) (op x0 (op (op x0 x0) x2))) x0) = x2))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op (op (op c910 (op c910 c900)) (op c910 (op (op c910 c910) c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 c900)) (op c910 h)) c910)) s2_4) : (op (op (op c910 (op c910 c900)) (op c910 (op (op c910 c910) c900))) c910) = (op (op (op c910 (op c910 c900)) (op c910 (op (op c910 c910) c901))) c910))).trans ((s2_7 c910 c900 c901) : (op (op (op c910 (op c910 c900)) (op c910 (op (op c910 c910) c901))) c910) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c910 (op c911 c900)) = (op c910 (op c911 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x2))) (op x0 (op (op x0 x0) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x2))) (op x0 (op (op x0 x0) x2))) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op x0 x0) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 x0) (i1 x1 x0)) = x1)
    have s4_8 : (op c910 (op c911 c900)) = (op c910 (op c911 c901)) := (hyp : (op c910 (op c911 c900)) = (op c910 (op c911 c901)))
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 (op (op x0 x0) x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) (op x0 (op (op x0 x0) x2))) x0)) (s4_5 x2 x0 x1).symm) : (op (op (op x0 (op x0 x1)) (op x0 (op (op x0 x0) x2))) x0) = (op (op (op x0 (op x0 (op (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2))) (op x0 (op (op x0 x0) x2))) x0)).trans ((s4_5 x0 (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2) : (op (op (op x0 (op x0 (op (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2))) (op x0 (op (op x0 x0) x2))) x0) = x2))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) (op x0 h)) x0)) (s4_6 x0 x2).symm) : (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) = (op (op (op x0 (op x0 x1)) (op x0 (op (op x0 x0) (i1 x2 x0)))) x0)).trans ((s4_13 x0 x1 (i1 x2 x0)) : (op (op (op x0 (op x0 x1)) (op x0 (op (op x0 x0) (i1 x2 x0)))) x0) = (i1 x2 x0)))
    have s4_19 : (i1 (op c911 c900) c910) = (i1 (op c911 c901) c910) := ((((s4_15 c910 c900 (op c911 c900)).symm : (i1 (op c911 c900) c910) = (op (op (op c910 (op c910 c900)) (op c910 (op c911 c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 c900)) h) c910)) s4_8) : (op (op (op c910 (op c910 c900)) (op c910 (op c911 c900))) c910) = (op (op (op c910 (op c910 c900)) (op c910 (op c911 c901))) c910))).trans ((s4_15 c910 c900 (op c911 c901)) : (op (op (op c910 (op c910 c900)) (op c910 (op c911 c901))) c910) = (i1 (op c911 c901) c910)))
    have s4_20 : (op c911 c900) = (op c911 c901) := ((((s4_6 c910 (op c911 c900)).symm : (op c911 c900) = (op (op c910 c910) (i1 (op c911 c900) c910))).trans ((congrArg (fun (h : M) => (op (op c910 c910) h)) s4_19) : (op (op c910 c910) (i1 (op c911 c900) c910)) = (op (op c910 c910) (i1 (op c911 c901) c910)))).trans ((s4_6 c910 (op c911 c901)) : (op (op c910 c910) (i1 (op c911 c901) c910)) = (op c911 c901)))
    have s4_21 : (i1 c900 c911) = (i1 c901 c911) := ((((s4_15 c911 c900 c900).symm : (i1 c900 c911) = (op (op (op c911 (op c911 c900)) (op c911 c900)) c911)).trans ((congrArg (fun (h : M) => (op (op (op c911 (op c911 c900)) h) c911)) s4_20) : (op (op (op c911 (op c911 c900)) (op c911 c900)) c911) = (op (op (op c911 (op c911 c900)) (op c911 c901)) c911))).trans ((s4_15 c911 c900 c901) : (op (op (op c911 (op c911 c900)) (op c911 c901)) c911) = (i1 c901 c911)))
    have s4_22 : c900 = c901 := ((((s4_6 c911 c900).symm : c900 = (op (op c911 c911) (i1 c900 c911))).trans ((congrArg (fun (h : M) => (op (op c911 c911) h)) s4_21) : (op (op c911 c911) (i1 c900 c911)) = (op (op c911 c911) (i1 c901 c911)))).trans ((s4_6 c911 c901) : (op (op c911 c911) (i1 c901 c911)) = c901))
    exact (s4_22 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op x1 (op x2 (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x2 x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x2 x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x2))) (op x0 (op (op x0 x0) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x2))) (op x0 (op (op x0 x0) x2))) x0) = x2)
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (i2 x2 x0 x1))) = x2 := fun x0 x1 x2 => ((e4 x0 x1 x2) : (op x0 (op x1 (i2 x2 x0 x1))) = x2)
  have e13 : ∀ (x0 x1 x3 : M), (op x1 (i2 (op x0 x3) x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x1 (i2 h x0 x1)), (e9 x0 x1 h)⟩) (op x1 (i2 (op x0 x3) x0 x1)) x3 (e9 x0 x1 (op x0 x3))
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (i2 x0 x1 x0)) := ⟨fun x0 x1 => (op x0 (i2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e14 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (i2 x1 x0 x1)))).trans ((e9 x0 x1 x1) : (op x0 (op x1 (i2 x1 x0 x1))) = x1))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e14 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (i2 (op x0 x1) x0 (op x0 x1)))).trans ((e13 x0 (op x0 x1) x1) : (op (op x0 x1) (i2 (op x0 x1) x0 (op x0 x1))) = x1))
  have e52 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 (op (op x0 x0) x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) (op x0 (op (op x0 x0) x2))) x0)) (e6 x2 x0 x1).symm) : (op (op (op x0 (op x0 x1)) (op x0 (op (op x0 x0) x2))) x0) = (op (op (op x0 (op x0 (op (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2))) (op x0 (op (op x0 x0) x2))) x0)).trans ((e6 x0 (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2) : (op (op (op x0 (op x0 (op (op (op x2 (op x2 (op x0 x1))) (op x2 (op (op x2 x2) x1))) x2))) (op x0 (op (op x0 x0) x2))) x0) = x2))
  have e64 : ∀ (x0 x1 x3 : M), (op (op x0 x0) (op (op (op x0 (op x0 x1)) (op x0 x3)) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) (op x0 h)) x0)) (fun (h : M) => ⟨(op (op x0 x0) h), (e52 x0 x1 h)⟩) (op (op x0 x0) (op (op (op x0 (op x0 x1)) (op x0 x3)) x0)) x3 (e52 x0 x1 (op (op (op x0 (op x0 x1)) (op x0 x3)) x0))
  have e65 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x0 (op x0 x1)) (op x0 x2)) x0)) = x2 := fun x0 x1 x2 => ((e64 x0 x1 x2) : (op (op x0 x0) (op (op (op x0 (op x0 x1)) (op x0 x2)) x0)) = x2)
  obtain ⟨d3, e103⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e104 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) x1)) = (d3 x1 x0) := fun x0 x1 => ((e103 x1 x0).symm : (op x0 (op (op x0 x0) x1)) = (d3 x1 x0))
  have e115 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 (d3 x1 x0) x0) := fun x0 x1 => (((e17 x0 (op (op x0 x0) x1)).symm : (op (op x0 x0) x1) = (d1 (op x0 (op (op x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e104 x0 x1)) : (d1 (op x0 (op (op x0 x0) x1)) x0) = (d1 (d3 x1 x0) x0)))
  have e143 : ∀ (x0 x1 x2 : M), (d1 (d3 (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) x0) x0) = x2 := fun x0 x1 x2 => (((e115 x0 (op (op (op x0 (op x0 x1)) (op x0 x2)) x0)).symm : (d1 (d3 (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) x0) x0) = (op (op x0 x0) (op (op (op x0 (op x0 x1)) (op x0 x2)) x0))).trans ((e65 x0 x1 x2) : (op (op x0 x0) (op (op (op x0 (op x0 x1)) (op x0 x2)) x0)) = x2))
  have e144 : ∀ (x0 x1 x3 : M), (d3 (op (op (op x0 (op x0 x1)) (op x0 (d1 x3 x0))) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(d3 (op (op (op x0 (op x0 x1)) (op x0 h)) x0) x0), (e143 x0 x1 h)⟩) (d3 (op (op (op x0 (op x0 x1)) (op x0 (d1 x3 x0))) x0) x0) x3 (e143 x0 x1 (d1 x3 x0))
  obtain ⟨d4, e145⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d3 (op (op (op x1 (op x1 x0)) (op x1 x0)) x1) x1) := ⟨fun x0 x1 => (d3 (op (op (op x1 (op x1 x0)) (op x1 x0)) x1) x1), fun x0 x1 => rfl⟩
  have e147 : ∀ (x0 x1 : M), (d1 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e145 x0 x1)) : (d1 (d4 x0 x1) x1) = (d1 (d3 (op (op (op x1 (op x1 x0)) (op x1 x0)) x1) x1) x1)).trans ((e143 x1 x0 x0) : (d1 (d3 (op (op (op x1 (op x1 x0)) (op x1 x0)) x1) x1) x1) = x0))
  have e148 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e145 (d1 x0 x1) x1) : (d4 (d1 x0 x1) x1) = (d3 (op (op (op x1 (op x1 (d1 x0 x1))) (op x1 (d1 x0 x1))) x1) x1)).trans ((e144 x1 (d1 x0 x1) x0) : (d3 (op (op (op x1 (op x1 (d1 x0 x1))) (op x1 (d1 x0 x1))) x1) x1) = x0))
  have e149 : ∀ (x0 x1 x2 : M), (d3 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op (op (op x0 (op x0 x1)) h) x0) x0)) (e16 x0 x2).symm) : (d3 (op (op (op x0 (op x0 x1)) x2) x0) x0) = (d3 (op (op (op x0 (op x0 x1)) (op x0 (d1 x2 x0))) x0) x0)).trans ((e144 x0 x1 x2) : (d3 (op (op (op x0 (op x0 x1)) (op x0 (d1 x2 x0))) x0) x0) = x2))
  have e173 : ∀ (x0 x1 : M), (op x0 x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e147 x1 x0).symm) : (op x0 x1) = (op x0 (d1 (d4 x1 x0) x0))).trans ((e16 x0 (d4 x1 x0)) : (op x0 (d1 (d4 x1 x0) x0)) = (d4 x1 x0)))
  have e288 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 (d4 x1 (d4 (d4 x2 x0) x0))) x0) = x1 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d3 h x0)) (e173 (d4 x1 (d4 (d4 x2 x0) x0)) x0).symm) : (d3 (d4 x0 (d4 x1 (d4 (d4 x2 x0) x0))) x0) = (d3 (op (d4 x1 (d4 (d4 x2 x0) x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d3 (op h x0) x0)) (e173 (d4 (d4 x2 x0) x0) x1).symm) : (d3 (op (d4 x1 (d4 (d4 x2 x0) x0)) x0) x0) = (d3 (op (op (d4 (d4 x2 x0) x0) x1) x0) x0))).trans ((congrArg (fun (h : M) => (d3 (op (op h x1) x0) x0)) (e173 x0 (d4 x2 x0)).symm) : (d3 (op (op (d4 (d4 x2 x0) x0) x1) x0) x0) = (d3 (op (op (op x0 (d4 x2 x0)) x1) x0) x0))).trans ((congrArg (fun (h : M) => (d3 (op (op (op x0 h) x1) x0) x0)) (e173 x0 x2).symm) : (d3 (op (op (op x0 (d4 x2 x0)) x1) x0) x0) = (d3 (op (op (op x0 (op x0 x2)) x1) x0) x0))).trans ((e149 x0 x2 x1) : (d3 (op (op (op x0 (op x0 x2)) x1) x0) x0) = x1))
  have e289 : ∀ (x0 x2 x3 : M), (d4 x0 (d4 (d3 x3 x0) (d4 (d4 x2 x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(d4 x0 (d4 h (d4 (d4 x2 x0) x0))), (e288 x0 h x2)⟩) (d4 x0 (d4 (d3 x3 x0) (d4 (d4 x2 x0) x0))) x3 (e288 x0 (d3 x3 x0) x2)
  have e290 : ∀ (x0 x1 x2 : M), (d4 x0 (d4 (d3 x1 x0) (d4 (d4 x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e289 x0 x2 x1) : (d4 x0 (d4 (d3 x1 x0) (d4 (d4 x2 x0) x0))) = x1)
  have e298 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 (d4 x1 (d4 x2 x0))) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d4 x0 (d4 x1 (d4 h x0))) x0)) (e148 x2 x0).symm) : (d3 (d4 x0 (d4 x1 (d4 x2 x0))) x0) = (d3 (d4 x0 (d4 x1 (d4 (d4 (d1 x2 x0) x0) x0))) x0)).trans ((e288 x0 x1 (d1 x2 x0)) : (d3 (d4 x0 (d4 x1 (d4 (d4 (d1 x2 x0) x0) x0))) x0) = x1))
  have e514 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 (d4 x1 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d4 x0 (d4 x1 h)) x0)) (e148 x2 x0).symm) : (d3 (d4 x0 (d4 x1 x2)) x0) = (d3 (d4 x0 (d4 x1 (d4 (d1 x2 x0) x0))) x0)).trans ((e298 x0 x1 (d1 x2 x0)) : (d3 (d4 x0 (d4 x1 (d4 (d1 x2 x0) x0))) x0) = x1))
  have e549 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d4 x0 h) x0)) (e290 x2 x1 x0).symm) : (d3 (d4 x0 x1) x0) = (d3 (d4 x0 (d4 x2 (d4 (d3 x1 x2) (d4 (d4 x0 x2) x2)))) x0)).trans ((e514 x0 x2 (d4 (d3 x1 x2) (d4 (d4 x0 x2) x2))) : (d3 (d4 x0 (d4 x2 (d4 (d3 x1 x2) (d4 (d4 x0 x2) x2)))) x0) = x2))
  intro ua ub
  exact (e549 ua ua ua).symm.trans (e549 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x1 x1)) x1) (op (op (op x0 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x1 x1)) x1) (op (op (op x0 x2) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) (op x0 x0)) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op (op c910 c900) c900) c910) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op h c900) c910) (op c910 c900)) c910) (op c910 c910))) s2_4) : (op (op (op (op (op (op c910 c900) c900) c910) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op (op (op c910 c901) c900) c910) (op c910 c900)) c910) (op c910 c910)))).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c910 c901) c900) c910) h) c910) (op c910 c910))) s2_4) : (op (op (op (op (op (op c910 c901) c900) c910) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c901 c900) : (op (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) c911) = (op (op c901 c910) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) (op x0 x0)) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 x2)) x1) (op x1 x1))) (s4_6 (op x1 x2) x0).symm) : (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 x2)) x1) (op x1 x1))).trans ((s4_5 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_19 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_10 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_10 (op (op x0 x1) (op x1 x0)) x1 x1) : (op (op (op (op (op (op x0 x1) (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_30 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_19 (op (op x0 x0) (op x0 x1)) x0).symm : x0 = (op (op (op (op x0 x0) (op x0 x1)) x0) (op x0 x0))).trans ((s4_10 x0 x0 x1) : (op (op (op (op x0 x0) (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_30 c900 c900).symm : c900 = c900).trans ((s4_30 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) x0) (op x0 x0)) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 : M), (op (op (i2 x0 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => ((e4 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) x2) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i1 x0 (op (i2 x0 x1 x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (i2 x0 x1 x2) x1))) (e9 x0 x1 x2).symm) : (i1 x0 (op (i2 x0 x1 x2) x1)) = (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1))).trans ((e8 (op (i2 x0 x1 x2) x1) x2) : (i1 (op (op (i2 x0 x1 x2) x1) x2) (op (i2 x0 x1 x2) x1)) = x2))
  have e41 : ∀ (x0 x1 x3 : M), (op (i2 x0 x1 (i1 x0 x3)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (i2 x0 x1 h) x1), (e20 x0 x1 h)⟩) (op (i2 x0 x1 (i1 x0 x3)) x1) x3 (e20 x0 x1 (i1 x0 x3))
  obtain ⟨d2, e42⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i2 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i2 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e44 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e42 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (i2 x0 x1 x1) x1))).trans ((e20 x0 x1 x1) : (i1 x0 (op (i2 x0 x1 x1) x1)) = x1))
  have e45 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e42 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e41 x0 (i1 x0 x1) x1) : (op (i2 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e48 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e44 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i1 x1 (d2 x0 x1)))).trans ((e7 (d2 x0 x1) x1) : (op (d2 x0 x1) (i1 x1 (d2 x0 x1))) = x1))
  have e51 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e8 x1 x0).symm) : (d2 x0 (op x1 x0)) = (d2 (i1 (op x1 x0) x1) (op x1 x0))).trans ((e45 (op x1 x0) x1) : (d2 (i1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e132 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 (op x3 (op x0 x0))) x2) x0) (op x0 (op x3 (op x0 x0)))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op (op (op x0 h) x2) x0) (op x0 h)) x0), (e6 x0 h x2)⟩) (op (op (op (op (op x0 (op x3 (op x0 x0))) x2) x0) (op x0 (op x3 (op x0 x0)))) x0) x3 (e6 x0 (op x3 (op x0 x0)) x2)
  obtain ⟨d3, e133⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op (op (op x1 x0) x0) x1) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op (op (op x1 x0) x0) x1) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e135 : ∀ (x0 x1 : M), (op (d3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e133 x0 x1)) : (op (d3 x0 x1) (op x1 x1)) = (op (op (op (op (op (op x1 x0) x0) x1) (op x1 x0)) x1) (op x1 x1))).trans ((e6 x1 x0 x0) : (op (op (op (op (op (op x1 x0) x0) x1) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e136 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e133 (op x0 (op x1 x1)) x1) : (d3 (op x0 (op x1 x1)) x1) = (op (op (op (op (op x1 (op x0 (op x1 x1))) (op x0 (op x1 x1))) x1) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e132 x1 (op x0 (op x1 x1)) x0) : (op (op (op (op (op x1 (op x0 (op x1 x1))) (op x0 (op x1 x1))) x1) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e138 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op (op x3 x0) (op x0 x0))) x2) x0) (op x0 (op (op x3 x0) (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) (op x0 x0))) (fun (h : M) => ⟨(op (op (op (op x0 h) x2) x0) (op x0 h)), (e6 x0 h x2)⟩) (op (op (op (op x0 (op (op x3 x0) (op x0 x0))) x2) x0) (op x0 (op (op x3 x0) (op x0 x0)))) x3 (e6 x0 (op (op x3 x0) (op x0 x0)) x2)
  obtain ⟨d4, e139⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op (op x1 x0) x0) x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e142 : ∀ (x0 x1 : M), (d4 (op (op x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((e139 (op (op x0 x1) (op x1 x1)) x1) : (d4 (op (op x0 x1) (op x1 x1)) x1) = (op (op (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op x0 x1) (op x1 x1))) x1) (op x1 (op (op x0 x1) (op x1 x1))))).trans ((e138 x1 (op (op x0 x1) (op x1 x1)) x0) : (op (op (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op x0 x1) (op x1 x1))) x1) (op x1 (op (op x0 x1) (op x1 x1)))) = x0))
  have e144 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op x1 x2)) x1) (op x1 x1))) (e7 (op x1 x2) x0).symm) : (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 x2)) x1) (op x1 x1))).trans ((e6 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) (op x1 x2)) x1) (op x1 x1)) = x2))
  have e152 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d3 x1 x0)) := fun x0 x1 => (((e8 (d3 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i1 (op (d3 x1 x0) (op x0 x0)) (d3 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d3 x1 x0))) (e135 x1 x0)) : (i1 (op (d3 x1 x0) (op x0 x0)) (d3 x1 x0)) = (i1 x1 (d3 x1 x0))))
  have e168 : ∀ (x1 x2 : M), (op (op (d4 x2 x1) x1) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d4 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 x1)), (e142 h x1)⟩) (op (op (d4 x2 x1) x1) (op x1 x1)) x2 (e142 (d4 x2 x1) x1)
  obtain ⟨d5, e169⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e170 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d5 x0 x1) := fun x0 x1 => ((e169 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d5 x0 x1))
  have e171 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e169 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (op x0 x1) (op x1 x1)) x1)).trans ((e142 x0 x1) : (d4 (op (op x0 x1) (op x1 x1)) x1) = x0))
  have e172 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e169 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op (op (d4 x0 x1) x1) (op x1 x1))).trans ((e168 x1 x0) : (op (op (d4 x0 x1) x1) (op x1 x1)) = x0))
  have e184 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 (d2 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e48 x1 x0).symm) : (op x0 (op x1 x1)) = (op (op (d2 x1 x0) x1) (op x1 x1))).trans ((e170 (d2 x1 x0) x1) : (op (op (d2 x1 x0) x1) (op x1 x1)) = (d5 (d2 x1 x0) x1)))
  have e190 : ∀ (x0 x1 : M), (d3 (d5 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e170 x0 x1).symm) : (d3 (d5 x0 x1) x1) = (d3 (op (op x0 x1) (op x1 x1)) x1)).trans ((e136 (op x0 x1) x1) : (d3 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e219 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) (i1 x2 (d3 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e152 x1 x2).symm) : (op (d3 x0 x1) (i1 x2 (d3 x2 x1))) = (op (d3 x0 x1) (op x1 x1))).trans ((e135 x0 x1) : (op (d3 x0 x1) (op x1 x1)) = x0))
  have e221 : ∀ (x0 x1 x2 : M), (d3 (op x0 (i1 x1 (d3 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op x0 h) x2)) (e152 x2 x1).symm) : (d3 (op x0 (i1 x1 (d3 x1 x2))) x2) = (d3 (op x0 (op x2 x2)) x2)).trans ((e136 x0 x2) : (d3 (op x0 (op x2 x2)) x2) = x0))
  have e288 : ∀ (x1 x2 x3 : M), (op (d3 x3 x2) (i1 x1 (d3 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x2)) (fun (h : M) => ⟨(op h (i1 x1 (d3 x1 x2))), (e221 h x1 x2)⟩) (op (d3 x3 x2) (i1 x1 (d3 x1 x2))) x3 (e221 (d3 x3 x2) x1 x2)
  obtain ⟨d6, e289⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op x0 (i1 x0 (d3 x0 x1))) := ⟨fun x0 x1 => (op x0 (i1 x0 (d3 x0 x1))), fun x0 x1 => rfl⟩
  have e291 : ∀ (x0 x1 : M), (d3 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e289 x0 x1)) : (d3 (d6 x0 x1) x1) = (d3 (op x0 (i1 x0 (d3 x0 x1))) x1)).trans ((e221 x0 x0 x1) : (d3 (op x0 (i1 x0 (d3 x0 x1))) x1) = x0))
  have e292 : ∀ (x0 x1 : M), (d6 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e289 (d3 x0 x1) x1) : (d6 (d3 x0 x1) x1) = (op (d3 x0 x1) (i1 (d3 x0 x1) (d3 (d3 x0 x1) x1)))).trans ((e288 (d3 x0 x1) x1 x0) : (op (d3 x0 x1) (i1 (d3 x0 x1) (d3 (d3 x0 x1) x1))) = x0))
  have e305 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (d3 x1 x2))) = (d6 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x1 (d3 x1 x2)))) (e291 x0 x2).symm) : (op x0 (i1 x1 (d3 x1 x2))) = (op (d3 (d6 x0 x2) x2) (i1 x1 (d3 x1 x2)))).trans ((e219 (d6 x0 x2) x2 x1) : (op (d3 (d6 x0 x2) x2) (i1 x1 (d3 x1 x2))) = (d6 x0 x2)))
  have e309 : ∀ (x0 x1 : M), (d6 (op x0 x1) x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h x1)) (e190 x0 x1).symm) : (d6 (op x0 x1) x1) = (d6 (d3 (d5 x0 x1) x1) x1)).trans ((e292 (d5 x0 x1) x1) : (d6 (d3 (d5 x0 x1) x1) x1) = (d5 x0 x1)))
  have e5753 : ∀ (x0 x1 x2 : M), (d5 (op (op x0 x1) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d5 h x1)) (e51 x1 (op (op x0 x1) (op x1 x2))).symm) : (d5 (op (op x0 x1) (op x1 x2)) x1) = (d5 (d2 x1 (op (op (op x0 x1) (op x1 x2)) x1)) x1)).trans ((e184 (op (op (op x0 x1) (op x1 x2)) x1) x1).symm : (d5 (d2 x1 (op (op (op x0 x1) (op x1 x2)) x1)) x1) = (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)))).trans ((e144 x0 x1 x2) : (op (op (op (op x0 x1) (op x1 x2)) x1) (op x1 x1)) = x2))
  have e5769 : ∀ (x0 x1 : M), (d5 (d5 x0 x1) x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d5 h x1)) (e309 x0 x1).symm) : (d5 (d5 x0 x1) x1) = (d5 (d6 (op x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e305 (op x0 x1) x0 x1).symm) : (d5 (d6 (op x0 x1) x1) x1) = (d5 (op (op x0 x1) (i1 x0 (d3 x0 x1))) x1))).trans ((congrArg (fun (h : M) => (d5 (op (op x0 x1) h) x1)) (e152 x1 x0).symm) : (d5 (op (op x0 x1) (i1 x0 (d3 x0 x1))) x1) = (d5 (op (op x0 x1) (op x1 x1)) x1))).trans ((e5753 x0 x1 x1) : (d5 (op (op x0 x1) (op x1 x1)) x1) = x1))
  have e5933 : ∀ (x0 x1 : M), (d5 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e172 x0 x1).symm) : (d5 x0 x1) = (d5 (d5 (d4 x0 x1) x1) x1)).trans ((e5769 (d4 x0 x1) x1) : (d5 (d5 (d4 x0 x1) x1) x1) = x1))
  have e5953 : ∀ (x0 x1 : M), (d4 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e5933 x1 x0).symm) : (d4 x0 x0) = (d4 (d5 x1 x0) x0)).trans ((e171 x1 x0) : (d4 (d5 x1 x0) x0) = x1))
  intro ua ub
  exact (e5953 ua ua).symm.trans (e5953 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x1) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

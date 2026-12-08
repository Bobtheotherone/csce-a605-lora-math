import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x1)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x1)) x0)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c900 (op c911 c910)) c900) = (op (op c901 (op c911 c910)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1)
    have s2_4 : (op (op c900 (op c911 c910)) c900) = (op (op c901 (op c911 c910)) c901) := (hyp : (op (op c900 (op c911 c910)) c900) = (op (op c901 (op c911 c910)) c901))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (s2_3 x0 x2 x0).symm) : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = (op (op (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op x0 x0)) x2)) x0) x0)) x1)) x0) x0)).trans ((s2_3 x0 x1 (op (op x0 (op (op x2 (op x0 x0)) x2)) x0)) : (op (op (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op x0 x0)) x2)) x0) x0)) x1)) x0) x0) = x1))
    have s2_8 : c900 = c901 := ((((s2_5 c900 c900 (op c911 c910)).symm : c900 = (op (op (op c900 (op (op c900 (op c911 c910)) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 (op c911 c910)) c900)) c900) c900) = (op (op (op c900 (op (op c901 (op c911 c910)) c901)) c900) c900))).trans ((s2_5 c900 c901 (op c911 c910)) : (op (op (op c900 (op (op c901 (op c911 c910)) c901)) c900) c900) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) (op x2 x1)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x2 x1)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x2 x1)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x2 x1)) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x0 (op x2 x1)) x0) x1 x2) x0 (e2 x1 x2 (op (op x0 (op x2 x1)) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c900 c911)) c910) = (op (op c910 (op c901 c911)) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op (i1 x0 x1 x2) (op x2 x1)) (i1 x0 x1 x2)) = x0 := fun x0 x1 x2 => ((e2 x1 x2 x0) : (op (op (i1 x0 x1 x2) (op x2 x1)) (i1 x0 x1 x2)) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (s4_5 x0 x2 x0).symm) : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = (op (op (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op x0 x0)) x2)) x0) x0)) x1)) x0) x0)).trans ((s4_5 x0 x1 (op (op x0 (op (op x2 (op x0 x0)) x2)) x0)) : (op (op (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op x0 x0)) x2)) x0) x0)) x1)) x0) x0) = x1))
    have s4_18 : ∀ (x0 x1 x2 : M), (op x0 (i1 x0 x1 (op x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x0 x1 (op x1 x2)))) (s4_6 x0 x1 (op x1 x2)).symm) : (op x0 (i1 x0 x1 (op x1 x2))) = (op (op (op (i1 x0 x1 (op x1 x2)) (op (op x1 x2) x1)) (i1 x0 x1 (op x1 x2))) (i1 x0 x1 (op x1 x2)))).trans ((s4_11 (i1 x0 x1 (op x1 x2)) x1 x2) : (op (op (op (i1 x0 x1 (op x1 x2)) (op (op x1 x2) x1)) (i1 x0 x1 (op x1 x2))) (i1 x0 x1 (op x1 x2))) = x1))
    have s4_24 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (s4_18 x2 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op x2 (i1 x2 x1 (op x1 x0))) x2)) x0) x0)).trans ((s4_11 x0 x2 (i1 x2 x1 (op x1 x0))) : (op (op (op x0 (op (op x2 (i1 x2 x1 (op x1 x0))) x2)) x0) x0) = x2))
    have s4_35 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s4_24 x2 x0 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op (op x2 (op x0 x1)) x2) x2)) x0) x0)).trans ((s4_24 x0 (op (op x2 (op x0 x1)) x2) x2) : (op (op (op x0 (op (op (op x2 (op x0 x1)) x2) x2)) x0) x0) = x2))
    exact (((s4_35 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s4_35 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op (i2 x3 x1 x2) x2)) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x0 x2)) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have j12 : ∀ (c910 c911 c900 c901 : M), (op c911 (op (op c910 (op c900 c911)) c910)) = (op c911 (op (op c910 (op c901 c911)) c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s12_13 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1)
    have s12_16 : ∀ (x0 x1 x2 : M), (op (op x0 (op (i2 x1 x0 x2) x2)) x0) = x1 := fun x0 x1 x2 => ((e4 x0 x2 x1) : (op (op x0 (op (i2 x1 x0 x2) x2)) x0) = x1)
    have s12_59 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s12_16 x2 x1 x0).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op x2 (op (i2 x1 x2 x0) x0)) x2)) x0) x0)).trans ((s12_13 x0 x2 (i2 x1 x2 x0)) : (op (op (op x0 (op (op x2 (op (i2 x1 x2 x0) x0)) x2)) x0) x0) = x2))
    exact (((s12_59 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s12_59 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i6, e12⟩ : ∃ i6 : M → M → M → M, ∀ (x1 x2 x3 : M), (op x2 (op (op x1 (op (i6 x3 x1 x2) x2)) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x2 (op (op x1 (op x0 x2)) x1))) (fun a b h => j12 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x2 (op (op x1 (op x0 x2)) x1))) (fun a b h => j12 x1 x2 a b h) x3)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1)
  have e16 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x1 x2)) x0) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op (op x0 (op x1 x2)) x0) x2 x1) = x0)
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (i6 x2 x1 x0) x0)) x1)) = x2 := fun x0 x1 x2 => ((e12 x1 x0 x2) : (op x0 (op (op x1 (op (i6 x2 x1 x0) x0)) x1)) = x2)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e29 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e28 x0 x1 x2).symm : (op (op x0 (op x1 x2)) x0) = (d1 x0 x1 x2))
  have e30 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e28 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op (op x0 (op x1 x2)) x0) x2 x1)).trans ((e16 x0 x1 x2) : (i1 (op (op x0 (op x1 x2)) x0) x2 x1) = x0))
  have e92 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (i6 x2 x1 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e29 x1 (i6 x2 x1 x0) x0).symm) : (op x0 (d1 x1 (i6 x2 x1 x0) x0)) = (op x0 (op (op x1 (op (i6 x2 x1 x0) x0)) x1))).trans ((e25 x0 x1 x2) : (op x0 (op (op x1 (op (i6 x2 x1 x0) x0)) x1)) = x2))
  have e93 : ∀ (x0 x1 x3 : M), (d1 x1 (i6 (op x0 x3) x1 x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 x1 (i6 h x1 x0) x0), (e92 x0 x1 h)⟩) (d1 x1 (i6 (op x0 x3) x1 x0) x0) x3 (e92 x0 x1 (op x0 x3))
  obtain ⟨d2, e94⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0 (i6 x0 x0 x1) x1) := ⟨fun x0 x1 => (d1 x0 (i6 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e96 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e94 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (d1 x1 (i6 x1 x1 x0) x0))).trans ((e92 x0 x1 x1) : (op x0 (d1 x1 (i6 x1 x1 x0) x0)) = x1))
  have e97 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e94 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (d1 (op x0 x1) (i6 (op x0 x1) (op x0 x1) x0) x0)).trans ((e93 x0 (op x0 x1) x1) : (d1 (op x0 x1) (i6 (op x0 x1) (op x0 x1) x0) x0) = x1))
  have e107 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d1 x0 x2 (d2 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e96 x2 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op x2 (d2 x1 x2))) x0)).trans ((e29 x0 x2 (d2 x1 x2)) : (op (op x0 (op x2 (d2 x1 x2))) x0) = (d1 x0 x2 (d2 x1 x2))))
  have e115 : ∀ (x0 x1 x2 : M), (d1 x0 (i6 x1 x0 x2) x2) = (d2 x1 x2) := fun x0 x1 x2 => (((e97 x2 (d1 x0 (i6 x1 x0 x2) x2)).symm : (d1 x0 (i6 x1 x0 x2) x2) = (d2 (op x2 (d1 x0 (i6 x1 x0 x2) x2)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e92 x2 x0 x1)) : (d2 (op x2 (d1 x0 (i6 x1 x0 x2) x2)) x2) = (d2 x1 x2)))
  have e160 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x0) (d2 x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d2 x1 x2) x2)) (e107 x0 x1 x2)) : (i1 (op (op x0 x1) x0) (d2 x1 x2) x2) = (i1 (d1 x0 x2 (d2 x1 x2)) (d2 x1 x2) x2)).trans ((e30 x0 x2 (d2 x1 x2)) : (i1 (d1 x0 x2 (d2 x1 x2)) (d2 x1 x2) x2) = x0))
  have e190 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) (d2 (op x1 x2) x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (d2 (op x1 x2) x3) x3)) (e29 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (d2 (op x1 x2) x3) x3) = (i1 (op (op x0 (op x1 x2)) x0) (d2 (op x1 x2) x3) x3)).trans ((e160 x0 (op x1 x2) x3) : (i1 (op (op x0 (op x1 x2)) x0) (d2 (op x1 x2) x3) x3) = x0))
  have e193 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (d2 (d2 x0 x1) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op h x1) (d2 (d2 x0 x1) x2) x2)) (e96 x1 x0).symm) : (i1 (op x0 x1) (d2 (d2 x0 x1) x2) x2) = (i1 (op (op x1 (d2 x0 x1)) x1) (d2 (d2 x0 x1) x2) x2)).trans ((e160 x1 (d2 x0 x1) x2) : (i1 (op (op x1 (d2 x0 x1)) x1) (d2 (d2 x0 x1) x2) x2) = x1))
  have e194 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 (d2 x2 x1)) (d2 x2 x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (d2 x2 x3) x3)) (e107 x0 x2 x1).symm) : (i1 (d1 x0 x1 (d2 x2 x1)) (d2 x2 x3) x3) = (i1 (op (op x0 x2) x0) (d2 x2 x3) x3)).trans ((e160 x0 x2 x3) : (i1 (op (op x0 x2) x0) (d2 x2 x3) x3) = x0))
  have e814 : ∀ (x1 x2 x3 x4 : M), (d1 (i1 x4 (d2 x2 x3) x3) x1 (d2 x2 x1)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i1 h (d2 x2 x3) x3)) (fun (h : M) => ⟨(d1 h x1 (d2 x2 x1)), (e194 h x1 x2 x3)⟩) (d1 (i1 x4 (d2 x2 x3) x3) x1 (d2 x2 x1)) x4 (e194 (i1 x4 (d2 x2 x3) x3) x1 x2 x3)
  obtain ⟨d5, e815⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 x0 (d2 x1 x0)) := ⟨fun x0 x1 => (d1 x0 x0 (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e816 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d5 x0 x1) := fun x0 x1 => (((e107 x0 x1 x0) : (op (op x0 x1) x0) = (d1 x0 x0 (d2 x1 x0))).trans ((e815 x0 x1).symm : (d1 x0 x0 (d2 x1 x0)) = (d5 x0 x1)))
  have e818 : ∀ (x0 x1 x2 : M), (d5 (i1 x0 (d2 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e815 (i1 x0 (d2 x1 x2) x2) x1) : (d5 (i1 x0 (d2 x1 x2) x2) x1) = (d1 (i1 x0 (d2 x1 x2) x2) (i1 x0 (d2 x1 x2) x2) (d2 x1 (i1 x0 (d2 x1 x2) x2)))).trans ((e814 (i1 x0 (d2 x1 x2) x2) x1 x2 x0) : (d1 (i1 x0 (d2 x1 x2) x2) (i1 x0 (d2 x1 x2) x2) (d2 x1 (i1 x0 (d2 x1 x2) x2))) = x0))
  have e849 : ∀ (x0 x1 : M), (d5 x0 (d2 x1 x0)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (d2 x1 x0))) (e193 x1 x0 x0).symm) : (d5 x0 (d2 x1 x0)) = (d5 (i1 (op x1 x0) (d2 (d2 x1 x0) x0) x0) (d2 x1 x0))).trans ((e818 (op x1 x0) (d2 x1 x0) x0) : (d5 (i1 (op x1 x0) (d2 (d2 x1 x0) x0) x0) (d2 x1 x0)) = (op x1 x0)))
  have e854 : ∀ (x0 x1 x2 : M), (d5 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h (op x1 x2))) (e190 x0 x1 x2 x0).symm) : (d5 x0 (op x1 x2)) = (d5 (i1 (d1 x0 x1 x2) (d2 (op x1 x2) x0) x0) (op x1 x2))).trans ((e818 (d1 x0 x1 x2) (op x1 x2) x0) : (d5 (i1 (d1 x0 x1 x2) (d2 (op x1 x2) x0) x0) (op x1 x2)) = (d1 x0 x1 x2)))
  have e5031 : ∀ (x0 x1 x2 : M), (op (d5 x0 (d1 x1 x2 x0)) x0) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op h x0)) (e816 x0 (d1 x1 x2 x0)).symm) : (op (d5 x0 (d1 x1 x2 x0)) x0) = (op (op (op x0 (d1 x1 x2 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e854 x1 x2 x0).symm) : (op (op (op x0 (d1 x1 x2 x0)) x0) x0) = (op (op (op x0 (d5 x1 (op x2 x0))) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e816 x1 (op x2 x0)).symm) : (op (op (op x0 (d5 x1 (op x2 x0))) x0) x0) = (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0))).trans ((e14 x0 x1 x2) : (op (op (op x0 (op (op x1 (op x2 x0)) x1)) x0) x0) = x1))
  have e5040 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x1)) (e849 x1 x0).symm) : (op (op x0 x1) x1) = (op (d5 x1 (d2 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (op (d5 x1 h) x1)) (e115 x2 x0 x1).symm) : (op (d5 x1 (d2 x0 x1)) x1) = (op (d5 x1 (d1 x2 (i6 x0 x2 x1) x1)) x1))).trans ((e5031 x1 x2 (i6 x0 x2 x1)) : (op (d5 x1 (d1 x2 (i6 x0 x2 x1) x1)) x1) = x2))
  intro ua ub
  exact (e5040 ua ua ua).symm.trans (e5040 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x2 x1)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

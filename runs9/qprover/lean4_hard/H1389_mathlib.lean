import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x0) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x0) (op x2 x2))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) x1) (op x2 x2))) = x1)
    have s2_4 : (op (op c910 c900) c900) = (op (op c910 c901) c901) := (hyp : (op (op c910 c900) c900) = (op (op c910 c901) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op (op c910 c900) c900) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 c900)))) s2_4) : (op c910 (op (op (op c910 c900) c900) (op c900 c900))) = (op c910 (op (op (op c910 c901) c901) (op c900 c900))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op (op c910 c901) c901) (op c900 c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) x1) (op x2 x2))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
    have s6_12 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s6_18 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x2))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x2)))) (s6_8 x0 x1).symm) : (op x0 (op x1 (op x2 x2))) = (op x0 (op (op (op x0 (i1 x1 x0)) (i1 x1 x0)) (op x2 x2)))).trans ((s6_7 x0 (i1 x1 x0) x2) : (op x0 (op (op (op x0 (i1 x1 x0)) (i1 x1 x0)) (op x2 x2))) = (i1 x1 x0)))
    have s6_26 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s6_18 x0 c900 c910).symm : (i1 c900 x0) = (op x0 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op x0 h)) s6_12) : (op x0 (op c900 (op c910 c910))) = (op x0 (op c901 (op c910 c910))))).trans ((s6_18 x0 c901 c910) : (op x0 (op c901 (op c910 c910))) = (i1 c901 x0)))
    have s6_29 : c900 = c901 := (((((s6_8 c900 c900).symm : c900 = (op (op c900 (i1 c900 c900)) (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op (op c900 h) (i1 c900 c900))) (s6_26 c900)) : (op (op c900 (i1 c900 c900)) (i1 c900 c900)) = (op (op c900 (i1 c901 c900)) (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c900 (i1 c901 c900)) h)) (s6_26 c900)) : (op (op c900 (i1 c901 c900)) (i1 c900 c900)) = (op (op c900 (i1 c901 c900)) (i1 c901 c900)))).trans ((s6_8 c900 c901) : (op (op c900 (i1 c901 c900)) (i1 c901 c900)) = c901))
    exact (s6_29 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x1 x1)) x1) x0 (e6 x1 (op x0 (op x1 x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) x1) (op x2 x2))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
  have e13 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 x1)) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x1 x1)) x1) = x0)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e27 : ∀ (x0 : M), (i3 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e17 x0).symm) : (i3 (d1 x0) x0) = (i3 (op x0 (op x0 x0)) x0)).trans ((e14 x0 x0) : (i3 (op x0 (op x0 x0)) x0) = x0))
  have e31 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 x3)) (op x0 x3)) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op x0 h) h) (op x2 x2)), (e8 x0 h x2)⟩) (op (op (op x0 (op x0 x3)) (op x0 x3)) (op x2 x2)) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d2, e32⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) x0) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e35 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e32 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op x0 (op x0 x1)) (op x0 x1)) (op (op x0 x1) (op x0 x1)))).trans ((e31 x0 (op x0 x1) x1) : (op (op (op x0 (op x0 x1)) (op x0 x1)) (op (op x0 x1) (op x0 x1))) = x1))
  have e36 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 x1)) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e31 x0 x2 x1) : (op (op (op x0 (op x0 x1)) (op x0 x1)) (op x2 x2)) = x1)
  have e39 : ∀ (x0 x1 : M), (op x0 (d1 (op (op x0 x1) x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e17 (op (op x0 x1) x1)).symm) : (op x0 (d1 (op (op x0 x1) x1))) = (op x0 (op (op (op x0 x1) x1) (op (op (op x0 x1) x1) (op (op x0 x1) x1))))).trans ((e8 x0 x1 (op (op x0 x1) x1)) : (op x0 (op (op (op x0 x1) x1) (op (op (op x0 x1) x1) (op (op x0 x1) x1)))) = x1))
  have e50 : ∀ (x0 : M), (d2 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e17 x0).symm) : (d2 (d1 x0) x0) = (d2 (op x0 (op x0 x0)) x0)).trans ((e35 x0 (op x0 x0)) : (d2 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e51 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (i3 x1 x0)) := fun x0 x1 => (((e35 (i3 x1 x0) (op x0 x0)).symm : (op x0 x0) = (d2 (op (i3 x1 x0) (op x0 x0)) (i3 x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i3 x1 x0))) (e13 x1 x0)) : (d2 (op (i3 x1 x0) (op x0 x0)) (i3 x1 x0)) = (d2 x1 (i3 x1 x0))))
  have e73 : ∀ (x0 x1 : M), (d2 (d2 x0 (i3 x0 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e51 x1 x0).symm) : (d2 (d2 x0 (i3 x0 x1)) x1) = (d2 (op x1 x1) x1)).trans ((e35 x1 x1) : (d2 (op x1 x1) x1) = x1))
  have e77 : ∀ (x0 x2 : M), (d1 (op (op x0 (op x0 x2)) (op x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 (op (op x0 h) h)), (e39 x0 h)⟩) (d1 (op (op x0 (op x0 x2)) (op x0 x2))) x2 (e39 x0 (op x0 x2))
  have e78 : ∀ (x0 x1 : M), (d1 (op (op x0 (op x0 x1)) (op x0 x1))) = x1 := fun x0 x1 => ((e77 x0 x1) : (d1 (op (op x0 (op x0 x1)) (op x0 x1))) = x1)
  have e84 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 h))) (e9 x0 x1).symm) : (op x0 (d1 x1)) = (op x0 (d1 (op (op x0 (i1 x1 x0)) (i1 x1 x0))))).trans ((e39 x0 (i1 x1 x0)) : (op x0 (d1 (op (op x0 (i1 x1 x0)) (i1 x1 x0)))) = (i1 x1 x0)))
  have e89 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) x1)) = (d2 x1 x0) := fun x0 x1 => (((e35 x0 (d1 (op (op x0 x1) x1))).symm : (d1 (op (op x0 x1) x1)) = (d2 (op x0 (d1 (op (op x0 x1) x1))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e39 x0 x1)) : (d2 (op x0 (d1 (op (op x0 x1) x1))) x0) = (d2 x1 x0)))
  have e95 : ∀ (x0 : M), (d1 (op (d1 x0) (op x0 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 (op h (op x0 x0)))) (e17 x0).symm) : (d1 (op (d1 x0) (op x0 x0))) = (d1 (op (op x0 (op x0 x0)) (op x0 x0)))).trans ((e78 x0 x0) : (d1 (op (op x0 (op x0 x0)) (op x0 x0))) = x0))
  have e113 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e84 x1 x0).symm) : (d2 (i1 x0 x1) x1) = (d2 (op x1 (d1 x0)) x1)).trans ((e35 x1 (d1 x0)) : (d2 (op x1 (d1 x0)) x1) = (d1 x0)))
  have e117 : ∀ (x1 : M), (op (d1 (d1 x1)) (op (d1 x1) (d1 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d1 h)) (fun (h : M) => ⟨(op (d1 h) (op h h)), (e95 h)⟩) (op (d1 (d1 x1)) (op (d1 x1) (d1 x1))) x1 (e95 (d1 x1))
  obtain ⟨d3, e118⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (d1 x0) (op x0 x0)) := ⟨fun x0 => (op (d1 x0) (op x0 x0)), fun x0 => rfl⟩
  have e119 : ∀ (x0 : M), (op (d1 x0) (op x0 x0)) = (d3 x0) := fun x0 => ((e118 x0).symm : (op (d1 x0) (op x0 x0)) = (d3 x0))
  have e120 : ∀ (x0 : M), (d1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e118 x0)) : (d1 (d3 x0)) = (d1 (op (d1 x0) (op x0 x0)))).trans ((e95 x0) : (d1 (op (d1 x0) (op x0 x0))) = x0))
  have e121 : ∀ (x0 : M), (d3 (d1 x0)) = x0 := fun x0 => (((e118 (d1 x0)) : (d3 (d1 x0)) = (op (d1 (d1 x0)) (op (d1 x0) (d1 x0)))).trans ((e117 x0) : (op (d1 (d1 x0)) (op (d1 x0) (d1 x0))) = x0))
  have e134 : ∀ (x0 : M), (i3 x0 (d3 x0)) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h (d3 x0))) (e120 x0).symm) : (i3 x0 (d3 x0)) = (i3 (d1 (d3 x0)) (d3 x0))).trans ((e27 (d3 x0)) : (i3 (d1 (d3 x0)) (d3 x0)) = (d3 x0)))
  have e136 : ∀ (x0 : M), (op (d3 x0) (d3 x0)) = (d2 x0 (d3 x0)) := fun x0 => (((e50 (d3 x0)).symm : (op (d3 x0) (d3 x0)) = (d2 (d1 (d3 x0)) (d3 x0))).trans ((congrArg (fun (h : M) => (d2 h (d3 x0))) (e120 x0)) : (d2 (d1 (d3 x0)) (d3 x0)) = (d2 x0 (d3 x0))))
  have e137 : ∀ (x0 x1 : M), (i1 (d3 x0) x1) = (op x1 x0) := fun x0 x1 => (((e84 x1 (d3 x0)).symm : (i1 (d3 x0) x1) = (op x1 (d1 (d3 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e120 x0)) : (op x1 (d1 (d3 x0))) = (op x1 x0)))
  have e145 : ∀ (x0 : M), (d2 (d3 x0) (d1 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h (d1 x0))) (e119 x0).symm) : (d2 (d3 x0) (d1 x0)) = (d2 (op (d1 x0) (op x0 x0)) (d1 x0))).trans ((e35 (d1 x0) (op x0 x0)) : (d2 (op (d1 x0) (op x0 x0)) (d1 x0)) = (op x0 x0)))
  have e158 : ∀ (x0 : M), (d2 (d2 x0 (d3 x0)) (d3 x0)) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 (d2 x0 h) (d3 x0))) (e134 x0).symm) : (d2 (d2 x0 (d3 x0)) (d3 x0)) = (d2 (d2 x0 (i3 x0 (d3 x0))) (d3 x0))).trans ((e73 x0 (d3 x0)) : (d2 (d2 x0 (i3 x0 (d3 x0))) (d3 x0)) = (d3 x0)))
  have e180 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d3 (d2 x1 x0)) := fun x0 x1 => (((e121 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d3 (d1 (op (op x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e89 x0 x1)) : (d3 (d1 (op (op x0 x1) x1))) = (d3 (d2 x1 x0))))
  have e203 : ∀ (x0 x1 : M), (d2 (d3 (d2 x0 x1)) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e180 x1 x0).symm) : (d2 (d3 (d2 x0 x1)) (op x1 x0)) = (d2 (op (op x1 x0) x0) (op x1 x0))).trans ((e35 (op x1 x0) x0) : (d2 (op (op x1 x0) x0) (op x1 x0)) = x0))
  have e228 : ∀ (x0 x1 : M), (op (d3 x0) (op x1 x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (d3 h) (op x1 x1))) (e35 x0 x0).symm) : (op (d3 x0) (op x1 x1)) = (op (d3 (d2 (op x0 x0) x0)) (op x1 x1))).trans ((congrArg (fun (h : M) => (op h (op x1 x1))) (e180 x0 (op x0 x0)).symm) : (op (d3 (d2 (op x0 x0) x0)) (op x1 x1)) = (op (op (op x0 (op x0 x0)) (op x0 x0)) (op x1 x1)))).trans ((e36 x0 x0 x1) : (op (op (op x0 (op x0 x0)) (op x0 x0)) (op x1 x1)) = x0))
  have e229 : ∀ (x1 x2 : M), (d3 (op x2 (op x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(d3 h), (e228 h x1)⟩) (d3 (op x2 (op x1 x1))) x2 (e228 (op x2 (op x1 x1)) x1)
  have e230 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 x1))) = x0 := fun x0 x1 => ((e229 x1 x0) : (d3 (op x0 (op x1 x1))) = x0)
  have e239 : ∀ (x1 x2 : M), (op (d3 x2) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(op h (op x1 x1)), (e230 h x1)⟩) (op (d3 x2) (op x1 x1)) x2 (e230 (d3 x2) x1)
  obtain ⟨d4, e240⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e241 : ∀ (x0 : M), (d1 x0) = (d4 x0) := fun x0 => (((e17 x0).symm : (d1 x0) = (op x0 (op x0 x0))).trans ((e240 x0).symm : (op x0 (op x0 x0)) = (d4 x0)))
  have e242 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e240 x0)) : (d3 (d4 x0)) = (d3 (op x0 (op x0 x0)))).trans ((e230 x0 x0) : (d3 (op x0 (op x0 x0))) = x0))
  have e243 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e240 (d3 x0)) : (d4 (d3 x0)) = (op (d3 x0) (op (d3 x0) (d3 x0)))).trans ((e239 (d3 x0) x0) : (op (d3 x0) (op (d3 x0) (d3 x0))) = x0))
  have e247 : ∀ (x0 : M), (d3 (d3 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e119 x0).symm) : (d3 (d3 x0)) = (d3 (op (d1 x0) (op x0 x0)))).trans ((e230 (d1 x0) x0) : (d3 (op (d1 x0) (op x0 x0))) = (d1 x0)))
  have e252 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((((congrArg (fun (h : M) => (op x0 h)) (e230 x0 x1).symm) : (op x0 x0) = (op x0 (d3 (op x0 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op h (d3 (op x0 (op x1 x1))))) (e230 x0 x1).symm) : (op x0 (d3 (op x0 (op x1 x1)))) = (op (d3 (op x0 (op x1 x1))) (d3 (op x0 (op x1 x1)))))).trans ((e136 (op x0 (op x1 x1))) : (op (d3 (op x0 (op x1 x1))) (d3 (op x0 (op x1 x1)))) = (d2 (op x0 (op x1 x1)) (d3 (op x0 (op x1 x1)))))).trans ((congrArg (fun (h : M) => (d2 (op x0 (op x1 x1)) h)) (e230 x0 x1)) : (d2 (op x0 (op x1 x1)) (d3 (op x0 (op x1 x1)))) = (d2 (op x0 (op x1 x1)) x0))).trans ((e35 x0 (op x1 x1)) : (d2 (op x0 (op x1 x1)) x0) = (op x1 x1)))
  have e253 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x1 := fun x0 x1 => ((((((congrArg (fun (h : M) => (d2 (op x0 x0) h)) (e230 x1 x0).symm) : (d2 (op x0 x0) x1) = (d2 (op x0 x0) (d3 (op x1 (op x0 x0))))).trans ((congrArg (fun (h : M) => (d2 h (d3 (op x1 (op x0 x0))))) (e35 x1 (op x0 x0)).symm) : (d2 (op x0 x0) (d3 (op x1 (op x0 x0)))) = (d2 (d2 (op x1 (op x0 x0)) x1) (d3 (op x1 (op x0 x0)))))).trans ((congrArg (fun (h : M) => (d2 (d2 (op x1 (op x0 x0)) h) (d3 (op x1 (op x0 x0))))) (e230 x1 x0).symm) : (d2 (d2 (op x1 (op x0 x0)) x1) (d3 (op x1 (op x0 x0)))) = (d2 (d2 (op x1 (op x0 x0)) (d3 (op x1 (op x0 x0)))) (d3 (op x1 (op x0 x0)))))).trans ((e158 (op x1 (op x0 x0))) : (d2 (d2 (op x1 (op x0 x0)) (d3 (op x1 (op x0 x0)))) (d3 (op x1 (op x0 x0)))) = (d3 (op x1 (op x0 x0))))).trans ((e230 x1 x0) : (d3 (op x1 (op x0 x0))) = x1))
  have e261 : ∀ (x0 x1 : M), (op x0 (d4 x1)) = (i1 x1 x0) := fun x0 x1 => (((e137 (d4 x1) x0).symm : (op x0 (d4 x1)) = (i1 (d3 (d4 x1)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e242 x1)) : (i1 (d3 (d4 x1)) x0) = (i1 x1 x0)))
  have e263 : ∀ (x0 : M), (d2 (d4 x0) x0) = (op x0 x0) := fun x0 => (((((congrArg (fun (h : M) => (d2 (d4 x0) h)) (e242 x0).symm) : (d2 (d4 x0) x0) = (d2 (d4 x0) (d3 (d4 x0)))).trans ((e136 (d4 x0)).symm : (d2 (d4 x0) (d3 (d4 x0))) = (op (d3 (d4 x0)) (d3 (d4 x0))))).trans ((congrArg (fun (h : M) => (op h (d3 (d4 x0)))) (e242 x0)) : (op (d3 (d4 x0)) (d3 (d4 x0))) = (op x0 (d3 (d4 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e242 x0)) : (op x0 (d3 (d4 x0))) = (op x0 x0)))
  have e267 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e242 x0).symm) : (op x0 (op x1 x1)) = (op (d3 (d4 x0)) (op x1 x1))).trans ((e228 (d4 x0) x1) : (op (d3 (d4 x0)) (op x1 x1)) = (d4 x0)))
  have e269 : ∀ (x0 : M), (d3 (d3 x0)) = (d4 x0) := fun x0 => (((e247 x0) : (d3 (d3 x0)) = (d1 x0)).trans ((e241 x0) : (d1 x0) = (d4 x0)))
  have e276 : ∀ (x0 : M), (d4 (d4 x0)) = (d3 x0) := fun x0 => (((e269 (d4 x0)).symm : (d4 (d4 x0)) = (d3 (d3 (d4 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e242 x0)) : (d3 (d3 (d4 x0))) = (d3 x0)))
  have e279 : ∀ (x0 x1 : M), (op x0 x0) = (d3 (op x1 x1)) := fun x0 x1 => (((e230 (op x0 x0) x0).symm : (op x0 x0) = (d3 (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e252 (op x0 x0) x1)) : (d3 (op (op x0 x0) (op x0 x0))) = (d3 (op x1 x1))))
  have e309 : ∀ (x0 : M), (d3 (op x0 x0)) = (op x0 x0) := fun x0 => ((((((e253 x0 (d3 (op x0 x0))).symm : (d3 (op x0 x0)) = (d2 (op x0 x0) (d3 (op x0 x0)))).trans ((e136 (op x0 x0)).symm : (d2 (op x0 x0) (d3 (op x0 x0))) = (op (d3 (op x0 x0)) (d3 (op x0 x0))))).trans ((congrArg (fun (h : M) => (op (d3 (op x0 x0)) h)) (e279 x0 x0).symm) : (op (d3 (op x0 x0)) (d3 (op x0 x0))) = (op (d3 (op x0 x0)) (op x0 x0)))).trans ((e267 (d3 (op x0 x0)) x0) : (op (d3 (op x0 x0)) (op x0 x0)) = (d4 (d3 (op x0 x0))))).trans ((e243 (op x0 x0)) : (d4 (d3 (op x0 x0))) = (op x0 x0)))
  have e350 : ∀ (x0 : M), (d2 (d3 x0) (d4 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 (d3 x0) h)) (e241 x0).symm) : (d2 (d3 x0) (d4 x0)) = (d2 (d3 x0) (d1 x0))).trans ((e145 x0) : (d2 (d3 x0) (d1 x0)) = (op x0 x0)))
  have e351 : ∀ (x0 : M), (op (d4 x0) (d3 x0)) = (d3 x0) := fun x0 => (((((e253 x0 (op (d4 x0) (d3 x0))).symm : (op (d4 x0) (d3 x0)) = (d2 (op x0 x0) (op (d4 x0) (d3 x0)))).trans ((congrArg (fun (h : M) => (d2 h (op (d4 x0) (d3 x0)))) (e309 x0).symm) : (d2 (op x0 x0) (op (d4 x0) (d3 x0))) = (d2 (d3 (op x0 x0)) (op (d4 x0) (d3 x0))))).trans ((congrArg (fun (h : M) => (d2 (d3 h) (op (d4 x0) (d3 x0)))) (e350 x0).symm) : (d2 (d3 (op x0 x0)) (op (d4 x0) (d3 x0))) = (d2 (d3 (d2 (d3 x0) (d4 x0))) (op (d4 x0) (d3 x0))))).trans ((e203 (d3 x0) (d4 x0)) : (d2 (d3 (d2 (d3 x0) (d4 x0))) (op (d4 x0) (d3 x0))) = (d3 x0)))
  have e354 : ∀ (x0 : M), (op x0 x0) = (d3 x0) := fun x0 => ((((e350 x0).symm : (op x0 x0) = (d2 (d3 x0) (d4 x0))).trans ((congrArg (fun (h : M) => (d2 h (d4 x0))) (e351 x0).symm) : (d2 (d3 x0) (d4 x0)) = (d2 (op (d4 x0) (d3 x0)) (d4 x0)))).trans ((e35 (d4 x0) (d3 x0)) : (d2 (op (d4 x0) (d3 x0)) (d4 x0)) = (d3 x0)))
  have e356 : ∀ (x0 : M), (i1 x0 x0) = (d4 x0) := fun x0 => ((((((e261 x0 x0).symm : (i1 x0 x0) = (op x0 (d4 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e269 x0).symm) : (op x0 (d4 x0)) = (op x0 (d3 (d3 x0))))).trans ((congrArg (fun (h : M) => (op h (d3 (d3 x0)))) (e243 x0).symm) : (op x0 (d3 (d3 x0))) = (op (d4 (d3 x0)) (d3 (d3 x0))))).trans ((e351 (d3 x0)) : (op (d4 (d3 x0)) (d3 (d3 x0))) = (d3 (d3 x0)))).trans ((e269 x0) : (d3 (d3 x0)) = (d4 x0)))
  have e364 : ∀ (x0 : M), (d3 x0) = (d4 x0) := fun x0 => ((((((e354 x0).symm : (d3 x0) = (op x0 x0)).trans ((e263 x0).symm : (op x0 x0) = (d2 (d4 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e356 x0).symm) : (d2 (d4 x0) x0) = (d2 (i1 x0 x0) x0))).trans ((e113 x0 x0) : (d2 (i1 x0 x0) x0) = (d1 x0))).trans ((e241 x0) : (d1 x0) = (d4 x0)))
  have e366 : ∀ (x0 : M), (d4 x0) = x0 := fun x0 => (((((e364 x0).symm : (d4 x0) = (d3 x0)).trans ((e276 x0).symm : (d3 x0) = (d4 (d4 x0)))).trans ((e364 (d4 x0)).symm : (d4 (d4 x0)) = (d3 (d4 x0)))).trans ((e242 x0) : (d3 (d4 x0)) = x0))
  have e368 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((((((e366 x0).symm : x0 = (d4 x0)).trans ((e364 x0).symm : (d4 x0) = (d3 x0))).trans ((e354 x0).symm : (d3 x0) = (op x0 x0))).trans ((e252 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e354 x1) : (op x1 x1) = (d3 x1))).trans ((e364 x1) : (d3 x1) = (d4 x1))).trans ((e366 x1) : (d4 x1) = x1))
  intro ua ub
  exact (e368 ua ua).symm.trans (e368 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x0) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

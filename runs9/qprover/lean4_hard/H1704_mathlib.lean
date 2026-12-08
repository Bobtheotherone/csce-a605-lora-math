import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 x2) x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 x2) x0)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 x2) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 x2) x1)) x2) = x1)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op (op c900 c900) (op (op c900 c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) h) c910)) s2_4) : (op (op (op c900 c900) (op (op c900 c910) c900)) c910) = (op (op (op c900 c900) (op (op c901 c910) c901)) c910))).trans ((s2_3 c900 c901 c910) : (op (op (op c900 c900) (op (op c901 c910) c901)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) x0) x1) x0 (e2 x1 (op (op x0 x1) x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 x2) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 x2) x1)) x2) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s6_12 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s6_21 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (s6_8 x1 x2).symm) : (op (op (op x0 x0) x1) x2) = (op (op (op x0 x0) (op (op (i1 x1 x2) x2) (i1 x1 x2))) x2)).trans ((s6_7 x0 (i1 x1 x2) x2) : (op (op (op x0 x0) (op (op (i1 x1 x2) x2) (i1 x1 x2))) x2) = (i1 x1 x2)))
    have s6_39 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s6_21 c910 c900 x0).symm : (i1 c900 x0) = (op (op (op c910 c910) c900) x0)).trans ((congrArg (fun (h : M) => (op h x0)) s6_12) : (op (op (op c910 c910) c900) x0) = (op (op (op c910 c910) c901) x0))).trans ((s6_21 c910 c901 x0) : (op (op (op c910 c910) c901) x0) = (i1 c901 x0)))
    have s6_45 : c900 = c901 := (((((s6_8 c900 c900).symm : c900 = (op (op (i1 c900 c900) c900) (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op (op h c900) (i1 c900 c900))) (s6_39 c900)) : (op (op (i1 c900 c900) c900) (i1 c900 c900)) = (op (op (i1 c901 c900) c900) (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c900) c900) h)) (s6_39 c900)) : (op (op (i1 c901 c900) c900) (i1 c900 c900)) = (op (op (i1 c901 c900) c900) (i1 c901 c900)))).trans ((s6_8 c901 c900) : (op (op (i1 c901 c900) c900) (i1 c901 c900)) = c901))
    exact (s6_45 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x1) x0) x1) x0 (e6 x1 (op (op x1 x1) x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 x2) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 x2) x1)) x2) = x1)
  have e9 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) x0) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op (op x0 x0) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 x0) (i3 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x0) x1) x0) = x1)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e16 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e33 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x3 x2) x2) (op x3 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h x2) h)), (e8 x0 h x2)⟩) (op (op x0 x0) (op (op (op x3 x2) x2) (op x3 x2))) x3 (e8 x0 (op x3 x2) x2)
  obtain ⟨d2, e34⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x0) (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op (op x0 x0) (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e35 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op x0 x1) x0)) = (d2 x0 x1) := fun x0 x1 => ((e34 x0 x1).symm : (op (op x0 x0) (op (op x0 x1) x0)) = (d2 x0 x1))
  have e37 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e34 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x0 x1) (op x0 x1)) (op (op (op x0 x1) x1) (op x0 x1)))).trans ((e33 (op x0 x1) x1 x0) : (op (op (op x0 x1) (op x0 x1)) (op (op (op x0 x1) x1) (op x0 x1))) = x0))
  have e41 : ∀ (x0 x1 : M), (op (d1 (op (op x0 x1) x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 (op (op x0 x1) x0)).symm) : (op (d1 (op (op x0 x1) x0)) x1) = (op (op (op (op (op x0 x1) x0) (op (op x0 x1) x0)) (op (op x0 x1) x0)) x1)).trans ((e8 (op (op x0 x1) x0) x0 x1) : (op (op (op (op (op x0 x1) x0) (op (op x0 x1) x0)) (op (op x0 x1) x0)) x1) = x0))
  have e42 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d1 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x1)) (e17 x1).symm) : (op (op (op x0 x0) (d1 x1)) x1) = (op (op (op x0 x0) (op (op x1 x1) x1)) x1)).trans ((e8 x0 x1 x1) : (op (op (op x0 x0) (op (op x1 x1) x1)) x1) = x1))
  have e55 : ∀ (x0 : M), (d2 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e17 x0).symm) : (d2 (d1 x0) x0) = (d2 (op (op x0 x0) x0) x0)).trans ((e37 (op x0 x0) x0) : (d2 (op (op x0 x0) x0) x0) = (op x0 x0)))
  have e56 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (i3 x1 x0)) := fun x0 x1 => (((e37 (op x0 x0) (i3 x1 x0)).symm : (op x0 x0) = (d2 (op (op x0 x0) (i3 x1 x0)) (i3 x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i3 x1 x0))) (e13 x0 x1)) : (d2 (op (op x0 x0) (i3 x1 x0)) (i3 x1 x0)) = (d2 x1 (i3 x1 x0))))
  have e59 : ∀ (x0 : M), (op (op x0 x0) (d1 x0)) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e17 x0).symm) : (op (op x0 x0) (d1 x0)) = (op (op x0 x0) (op (op x0 x0) x0))).trans ((e35 x0 x0) : (op (op x0 x0) (op (op x0 x0) x0)) = (d2 x0 x0)))
  have e84 : ∀ (x1 x2 : M), (d1 (op (op (op x2 x1) x1) (op x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(d1 (op (op h x1) h)), (e41 h x1)⟩) (d1 (op (op (op x2 x1) x1) (op x2 x1))) x2 (e41 (op x2 x1) x1)
  have e85 : ∀ (x0 x1 : M), (d1 (op (op (op x0 x1) x1) (op x0 x1))) = x0 := fun x0 x1 => ((e84 x1 x0) : (d1 (op (op (op x0 x1) x1) (op x0 x1))) = x0)
  have e88 : ∀ (x0 : M), (op (d1 (d1 x0)) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (d1 h) x0)) (e17 x0).symm) : (op (d1 (d1 x0)) x0) = (op (d1 (op (op x0 x0) x0)) x0)).trans ((e41 x0 x0) : (op (d1 (op (op x0 x0) x0)) x0) = x0))
  have e92 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h) x1)) (e9 x0 x1).symm) : (op (d1 x0) x1) = (op (d1 (op (op (i1 x0 x1) x1) (i1 x0 x1))) x1)).trans ((e41 (i1 x0 x1) x1) : (op (d1 (op (op (i1 x0 x1) x1) (i1 x0 x1))) x1) = (i1 x0 x1)))
  have e106 : ∀ (x0 : M), (d1 (d1 x0)) = (d2 x0 x0) := fun x0 => (((e37 (d1 (d1 x0)) x0).symm : (d1 (d1 x0)) = (d2 (op (d1 (d1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e88 x0)) : (d2 (op (d1 (d1 x0)) x0) x0) = (d2 x0 x0)))
  have e116 : ∀ (x0 : M), (d1 (op (d1 x0) (op x0 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 (op h (op x0 x0)))) (e17 x0).symm) : (d1 (op (d1 x0) (op x0 x0))) = (d1 (op (op (op x0 x0) x0) (op x0 x0)))).trans ((e85 x0 x0) : (d1 (op (op (op x0 x0) x0) (op x0 x0))) = x0))
  have e147 : ∀ (x0 : M), (d1 (i1 x0 (op x0 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e92 x0 (op x0 x0)).symm) : (d1 (i1 x0 (op x0 x0))) = (d1 (op (d1 x0) (op x0 x0)))).trans ((e116 x0) : (d1 (op (d1 x0) (op x0 x0))) = x0))
  obtain ⟨d3, e149⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i1 x0 (op x0 x0)) := ⟨fun x0 => (i1 x0 (op x0 x0)), fun x0 => rfl⟩
  have e150 : ∀ (x0 : M), (i1 x0 (op x0 x0)) = (d3 x0) := fun x0 => ((e149 x0).symm : (i1 x0 (op x0 x0)) = (d3 x0))
  have e151 : ∀ (x0 : M), (d1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e149 x0)) : (d1 (d3 x0)) = (d1 (i1 x0 (op x0 x0)))).trans ((e147 x0) : (d1 (i1 x0 (op x0 x0))) = x0))
  have e167 : ∀ (x0 x1 : M), (i1 (d3 x0) x1) = (op x0 x1) := fun x0 x1 => (((e92 (d3 x0) x1).symm : (i1 (d3 x0) x1) = (op (d1 (d3 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e151 x0)) : (op (d1 (d3 x0)) x1) = (op x0 x1)))
  have e209 : ∀ (x0 x1 : M), (d2 x0 x0) = (op (op x1 x1) (d1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e42 x1 x0).symm) : (d2 x0 x0) = (d2 (op (op (op x1 x1) (d1 x0)) x0) x0)).trans ((e37 (op (op x1 x1) (d1 x0)) x0) : (d2 (op (op (op x1 x1) (d1 x0)) x0) x0) = (op (op x1 x1) (d1 x0))))
  have e221 : ∀ (x0 : M), (i3 (d2 x0 x0) x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e59 x0).symm) : (i3 (d2 x0 x0) x0) = (i3 (op (op x0 x0) (d1 x0)) x0)).trans ((e14 x0 (d1 x0)) : (i3 (op (op x0 x0) (d1 x0)) x0) = (d1 x0)))
  have e234 : ∀ (x0 : M), (i3 (d1 (d1 x0)) x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e106 x0)) : (i3 (d1 (d1 x0)) x0) = (i3 (d2 x0 x0) x0)).trans ((e221 x0) : (i3 (d2 x0 x0) x0) = (d1 x0)))
  have e235 : ∀ (x0 : M), (i1 x0 (d1 x0)) = (op x0 x0) := fun x0 => (((((e92 x0 (d1 x0)).symm : (i1 x0 (d1 x0)) = (op (d1 x0) (d1 x0))).trans ((e55 (d1 x0)).symm : (op (d1 x0) (d1 x0)) = (d2 (d1 (d1 x0)) (d1 x0)))).trans ((congrArg (fun (h : M) => (d2 (d1 (d1 x0)) h)) (e234 x0).symm) : (d2 (d1 (d1 x0)) (d1 x0)) = (d2 (d1 (d1 x0)) (i3 (d1 (d1 x0)) x0)))).trans ((e56 x0 (d1 (d1 x0))).symm : (d2 (d1 (d1 x0)) (i3 (d1 (d1 x0)) x0)) = (op x0 x0)))
  have e239 : ∀ (x0 : M), (i3 (d1 x0) (d3 x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i3 (d1 h) (d3 x0))) (e151 x0).symm) : (i3 (d1 x0) (d3 x0)) = (i3 (d1 (d1 (d3 x0))) (d3 x0))).trans ((e234 (d3 x0)) : (i3 (d1 (d1 (d3 x0))) (d3 x0)) = (d1 (d3 x0)))).trans ((e151 x0) : (d1 (d3 x0)) = x0))
  have e242 : ∀ (x0 : M), (op (d3 x0) (d3 x0)) = (op x0 x0) := fun x0 => ((((e56 (d3 x0) (d1 x0)) : (op (d3 x0) (d3 x0)) = (d2 (d1 x0) (i3 (d1 x0) (d3 x0)))).trans ((congrArg (fun (h : M) => (d2 (d1 x0) h)) (e239 x0)) : (d2 (d1 x0) (i3 (d1 x0) (d3 x0))) = (d2 (d1 x0) x0))).trans ((e55 x0) : (d2 (d1 x0) x0) = (op x0 x0)))
  have e275 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d3 (d3 x0)) := fun x0 => ((((e167 x0 (op x0 x0)).symm : (op x0 (op x0 x0)) = (i1 (d3 x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (i1 (d3 x0) h)) (e242 x0).symm) : (i1 (d3 x0) (op x0 x0)) = (i1 (d3 x0) (op (d3 x0) (d3 x0))))).trans ((e150 (d3 x0)) : (i1 (d3 x0) (op (d3 x0) (d3 x0))) = (d3 (d3 x0))))
  have e405 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e151 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d3 x1)))).trans ((e209 (d3 x1) x0).symm : (op (op x0 x0) (d1 (d3 x1))) = (d2 (d3 x1) (d3 x1)))).trans ((e106 (d3 x1)).symm : (d2 (d3 x1) (d3 x1)) = (d1 (d1 (d3 x1))))).trans ((congrArg (fun (h : M) => (d1 h)) (e151 x1)) : (d1 (d1 (d3 x1))) = (d1 x1)))
  have e421 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e55 x0).symm : (op x0 x0) = (d2 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e405 x1 x0).symm) : (d2 (d1 x0) x0) = (d2 (op (op x1 x1) x0) x0))).trans ((e37 (op x1 x1) x0) : (d2 (op (op x1 x1) x0) x0) = (op x1 x1)))
  have e438 : ∀ (x0 x1 : M), (i1 x0 (op x1 x1)) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e421 x0 x1).symm) : (i1 x0 (op x1 x1)) = (i1 x0 (op x0 x0))).trans ((e150 x0) : (i1 x0 (op x0 x0)) = (d3 x0)))
  have e444 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 (d3 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e421 x0 x1).symm) : (op x0 (op x1 x1)) = (op x0 (op x0 x0))).trans ((e275 x0) : (op x0 (op x0 x0)) = (d3 (d3 x0))))
  have e503 : ∀ (x0 : M), (d3 (op (d3 (d3 x0)) x0)) = x0 := fun x0 => ((((e438 (op (d3 (d3 x0)) x0) x0).symm : (d3 (op (d3 (d3 x0)) x0)) = (i1 (op (d3 (d3 x0)) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (i1 (op h x0) (op x0 x0))) (e444 x0 x0).symm) : (i1 (op (d3 (d3 x0)) x0) (op x0 x0)) = (i1 (op (op x0 (op x0 x0)) x0) (op x0 x0)))).trans ((e10 x0 (op x0 x0)) : (i1 (op (op x0 (op x0 x0)) x0) (op x0 x0)) = x0))
  obtain ⟨d4, e507⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (d3 (d3 x0)) x0) := ⟨fun x0 => (op (d3 (d3 x0)) x0), fun x0 => rfl⟩
  have e508 : ∀ (x0 : M), (op (d3 (d3 x0)) x0) = (d4 x0) := fun x0 => ((e507 x0).symm : (op (d3 (d3 x0)) x0) = (d4 x0))
  have e509 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e507 x0)) : (d3 (d4 x0)) = (d3 (op (d3 (d3 x0)) x0))).trans ((e503 x0) : (d3 (op (d3 (d3 x0)) x0)) = x0))
  have e521 : ∀ (x0 : M), (d1 x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h)) (e509 x0).symm) : (d1 x0) = (d1 (d3 (d4 x0)))).trans ((e151 (d4 x0)) : (d1 (d3 (d4 x0))) = (d4 x0)))
  have e523 : ∀ (x0 x1 : M), (op (d4 x0) x1) = (i1 x0 x1) := fun x0 x1 => (((e167 (d4 x0) x1).symm : (op (d4 x0) x1) = (i1 (d3 (d4 x0)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e509 x0)) : (i1 (d3 (d4 x0)) x1) = (i1 x0 x1)))
  have e532 : ∀ (x0 : M), (d2 (d4 x0) x0) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e508 x0).symm) : (d2 (d4 x0) x0) = (d2 (op (d3 (d3 x0)) x0) x0)).trans ((e37 (d3 (d3 x0)) x0) : (d2 (op (d3 (d3 x0)) x0) x0) = (d3 (d3 x0))))
  have e541 : ∀ (x0 : M), (d2 (d4 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e521 x0).symm) : (d2 (d4 x0) x0) = (d2 (d1 x0) x0)).trans ((e55 x0) : (d2 (d1 x0) x0) = (op x0 x0)))
  have e543 : ∀ (x0 : M), (i1 x0 (d4 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 x0 h)) (e521 x0).symm) : (i1 x0 (d4 x0)) = (i1 x0 (d1 x0))).trans ((e235 x0) : (i1 x0 (d1 x0)) = (op x0 x0)))
  have e546 : ∀ (x0 : M), (op x0 x0) = (d3 (d3 x0)) := fun x0 => (((e541 x0).symm : (op x0 x0) = (d2 (d4 x0) x0)).trans ((e532 x0) : (d2 (d4 x0) x0) = (d3 (d3 x0))))
  have e548 : ∀ (x0 : M), (d3 (d3 x0)) = (d3 x0) := fun x0 => ((((((e546 x0).symm : (d3 (d3 x0)) = (op x0 x0)).trans ((e543 x0).symm : (op x0 x0) = (i1 x0 (d4 x0)))).trans ((e523 x0 (d4 x0)).symm : (i1 x0 (d4 x0)) = (op (d4 x0) (d4 x0)))).trans ((e546 (d4 x0)) : (op (d4 x0) (d4 x0)) = (d3 (d3 (d4 x0))))).trans ((congrArg (fun (h : M) => (d3 h)) (e509 x0)) : (d3 (d3 (d4 x0))) = (d3 x0)))
  have e552 : ∀ (x0 : M), (d3 x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d3 h)) (e509 x0).symm) : (d3 x0) = (d3 (d3 (d4 x0)))).trans ((e548 (d4 x0)) : (d3 (d3 (d4 x0))) = (d3 (d4 x0)))).trans ((e509 x0) : (d3 (d4 x0)) = x0))
  have e555 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((((((e552 x0).symm : x0 = (d3 x0)).trans ((congrArg (fun (h : M) => (d3 h)) (e552 x0).symm) : (d3 x0) = (d3 (d3 x0)))).trans ((e546 x0).symm : (d3 (d3 x0)) = (op x0 x0))).trans ((e421 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e546 x1) : (op x1 x1) = (d3 (d3 x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e552 x1)) : (d3 (d3 x1)) = (d3 x1))).trans ((e552 x1) : (d3 x1) = x1))
  intro ua ub
  exact (e555 ua ua).symm.trans (e555 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 x2) x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

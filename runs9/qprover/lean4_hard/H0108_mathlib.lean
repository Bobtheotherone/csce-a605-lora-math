import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x0 x0) x0) (op x2 x2))) x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x0 x0) x0) (op x2 x2))) x2)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op (op c900 c900) c900) (op c910 c910))) = (op c901 (op (op (op c901 c901) c901) (op c910 c910))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op (op (op x1 x1) x1) (op x2 x2))) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op (op (op x1 x1) x1) (op x2 x2))) x2)) = x1)
    have s2_4 : (op c900 (op (op (op c900 c900) c900) (op c910 c910))) = (op c901 (op (op (op c901 c901) c901) (op c910 c910))) := (hyp : (op c900 (op (op (op c900 c900) c900) (op c910 c910))) = (op c901 (op (op (op c901 c901) c901) (op c910 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op c900 c900) (op (op c900 (op (op (op c900 c900) c900) (op c910 c910))) c910))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op h c910))) s2_4) : (op (op c900 c900) (op (op c900 (op (op (op c900 c900) c900) (op c910 c910))) c910)) = (op (op c900 c900) (op (op c901 (op (op (op c901 c901) c901) (op c910 c910))) c910)))).trans ((s2_3 c900 c901 c910) : (op (op c900 c900) (op (op c901 (op (op (op c901 c901) c901) (op c910 c910))) c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op (op (i1 x2 x1) (i1 x2 x1)) (i1 x2 x1)) (op x1 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op (op x0 x0) x0) (op x1 x1)))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op (op x0 x0) x0) (op x1 x1)))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op (op (op x0 x0) x0) (op x1 x1))) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op (op (op x0 x0) x0) (op x1 x1))) x1) x0 (e2 x1 (op x0 (op (op (op x0 x0) x0) (op x1 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op (op (op x1 x1) x1) (op x2 x2))) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op (op (op x1 x1) x1) (op x2 x2))) x2)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op (op (op x0 x0) x0) (op x1 x1))) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op (op (op x0 x0) x0) (op x1 x1))) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op (op (i1 x2 x1) (i1 x2 x1)) (i1 x2 x1)) (op x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op (op (op h h) h) (op x1 x1))), (e6 h x1)⟩) (op (i1 x2 x1) (op (op (op (i1 x2 x1) (i1 x2 x1)) (i1 x2 x1)) (op x1 x1))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op (op x0 x0) x0) (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op (op (op x0 x0) x0) (op x1 x1))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op (op x0 x0) x0) (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op (op x0 x0) x0) (op x1 x1))) = (d1 x0 x1))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (op (op (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) (op x1 x1)))).trans ((e7 x1 x0) : (op (i1 x0 x1) (op (op (op (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) (op x1 x1))) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d1 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x2))) (e9 x1 x2).symm) : (op (op x0 x0) (op (d1 x1 x2) x2)) = (op (op x0 x0) (op (op x1 (op (op (op x1 x1) x1) (op x2 x2))) x2))).trans ((e4 x0 x1 x2) : (op (op x0 x0) (op (op x1 (op (op (op x1 x1) x1) (op x2 x2))) x2)) = x1))
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op (d1 x0 x0) x0) = (d2 x0) := fun x0 => ((e16 x0).symm : (op (d1 x0 x0) x0) = (d2 x0))
  have e18 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e16 x1)) : (op (op x0 x0) (d2 x1)) = (op (op x0 x0) (op (d1 x1 x1) x1))).trans ((e14 x0 x1 x1) : (op (op x0 x0) (op (d1 x1 x1) x1)) = x1))
  have e26 : ∀ (x0 x1 : M), (op (d2 x0) (op x0 (op x1 x1))) = (d1 (d2 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0) (op h (op x1 x1)))) (e18 (d2 x0) x0).symm) : (op (d2 x0) (op x0 (op x1 x1))) = (op (d2 x0) (op (op (op (d2 x0) (d2 x0)) (d2 x0)) (op x1 x1)))).trans ((e9 (d2 x0) x1) : (op (d2 x0) (op (op (op (d2 x0) (d2 x0)) (d2 x0)) (op x1 x1))) = (d1 (d2 x0) x1)))
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e29 : ∀ (x0 : M), (op (op x0 x0) x0) = (d3 x0) := fun x0 => ((e28 x0).symm : (op (op x0 x0) x0) = (d3 x0))
  have e38 : ∀ (x0 x1 : M), (d3 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e29 (op (d1 x0 x1) x1)).symm : (d3 (op (d1 x0 x1) x1)) = (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1))).trans ((e14 (op (d1 x0 x1) x1) x0 x1) : (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x1)) = x0))
  obtain ⟨d4, e40⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e41 : ∀ (x0 : M), (d3 x0) = (d4 x0) := fun x0 => (((e29 x0).symm : (d3 x0) = (op (op x0 x0) x0)).trans ((e40 x0).symm : (op (op x0 x0) x0) = (d4 x0)))
  obtain ⟨d5, e52⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e53 : ∀ (x0 : M), (d2 x0) = (d5 x0) := fun x0 => (((e17 x0).symm : (d2 x0) = (op (d1 x0 x0) x0)).trans ((e52 x0).symm : (op (d1 x0 x0) x0) = (d5 x0)))
  have e70 : ∀ (x0 x1 : M), (op (op x0 x0) (d5 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e53 x1).symm) : (op (op x0 x0) (d5 x1)) = (op (op x0 x0) (d2 x1))).trans ((e18 x0 x1) : (op (op x0 x0) (d2 x1)) = x1))
  obtain ⟨d6, e76⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e77 : ∀ (x0 : M), (d4 x0) = (d6 x0) := fun x0 => ((((e41 x0).symm : (d4 x0) = (d3 x0)).trans ((e29 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e76 x0).symm : (op (op x0 x0) x0) = (d6 x0)))
  have e83 : ∀ (x0 x1 : M), (d6 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => ((((e77 (op (d1 x0 x1) x1)).symm : (d6 (op (d1 x0 x1) x1)) = (d4 (op (d1 x0 x1) x1))).trans ((e41 (op (d1 x0 x1) x1)).symm : (d4 (op (d1 x0 x1) x1)) = (d3 (op (d1 x0 x1) x1)))).trans ((e38 x0 x1) : (d3 (op (d1 x0 x1) x1)) = x0))
  obtain ⟨d7, e85⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e86 : ∀ (x0 : M), (d5 x0) = (d7 x0) := fun x0 => ((((e53 x0).symm : (d5 x0) = (d2 x0)).trans ((e17 x0).symm : (d2 x0) = (op (d1 x0 x0) x0))).trans ((e85 x0).symm : (op (d1 x0 x0) x0) = (d7 x0)))
  have e101 : ∀ (x0 x1 : M), (op (op x0 x0) (d7 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e86 x1).symm) : (op (op x0 x0) (d7 x1)) = (op (op x0 x0) (d5 x1))).trans ((e70 x0 x1) : (op (op x0 x0) (d5 x1)) = x1))
  obtain ⟨d8, e107⟩ : ∃ d8 : M → M, ∀ (x0 : M), (d8 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e108 : ∀ (x0 : M), (d6 x0) = (d8 x0) := fun x0 => (((((e77 x0).symm : (d6 x0) = (d4 x0)).trans ((e41 x0).symm : (d4 x0) = (d3 x0))).trans ((e29 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e107 x0).symm : (op (op x0 x0) x0) = (d8 x0)))
  have e114 : ∀ (x0 x1 : M), (d8 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e108 (op (d1 x0 x1) x1)).symm : (d8 (op (d1 x0 x1) x1)) = (d6 (op (d1 x0 x1) x1))).trans ((e83 x0 x1) : (d6 (op (d1 x0 x1) x1)) = x0))
  have e115 : ∀ (x1 x2 : M), (op (d1 (d8 x2) x1) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d8 h)) (fun (h : M) => ⟨(op (d1 h x1) x1), (e114 h x1)⟩) (op (d1 (d8 x2) x1) x1) x2 (e114 (d8 x2) x1)
  obtain ⟨d9, e116⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (op (d1 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0) x0), fun x0 => rfl⟩
  have e117 : ∀ (x0 : M), (d7 x0) = (d9 x0) := fun x0 => (((((e86 x0).symm : (d7 x0) = (d5 x0)).trans ((e53 x0).symm : (d5 x0) = (d2 x0))).trans ((e17 x0).symm : (d2 x0) = (op (d1 x0 x0) x0))).trans ((e116 x0).symm : (op (d1 x0 x0) x0) = (d9 x0)))
  have e119 : ∀ (x0 : M), (d9 (d8 x0)) = x0 := fun x0 => (((e116 (d8 x0)) : (d9 (d8 x0)) = (op (d1 (d8 x0) (d8 x0)) (d8 x0))).trans ((e115 (d8 x0) x0) : (op (d1 (d8 x0) (d8 x0)) (d8 x0)) = x0))
  have e127 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = (d9 x0) := fun x0 x1 => (((e119 (op (d1 x0 x1) x1)).symm : (op (d1 x0 x1) x1) = (d9 (d8 (op (d1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d9 h)) (e114 x0 x1)) : (d9 (d8 (op (d1 x0 x1) x1))) = (d9 x0)))
  have e132 : ∀ (x0 x1 : M), (op (op x0 x0) (d9 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e117 x1).symm) : (op (op x0 x0) (d9 x1)) = (op (op x0 x0) (d7 x1))).trans ((e101 x0 x1) : (op (op x0 x0) (d7 x1)) = x1))
  have e133 : ∀ (x0 x2 : M), (d9 (op (op x0 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(d9 h), (e132 x0 h)⟩) (d9 (op (op x0 x0) x2)) x2 (e132 x0 (op (op x0 x0) x2))
  have e134 : ∀ (x0 x1 : M), (d9 (op (op x0 x0) x1)) = x1 := fun x0 x1 => ((e133 x0 x1) : (d9 (op (op x0 x0) x1)) = x1)
  obtain ⟨d10, e138⟩ : ∃ d10 : M → M, ∀ (x0 : M), (d10 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e139 : ∀ (x0 : M), (d8 x0) = (d10 x0) := fun x0 => ((((((e108 x0).symm : (d8 x0) = (d6 x0)).trans ((e77 x0).symm : (d6 x0) = (d4 x0))).trans ((e41 x0).symm : (d4 x0) = (d3 x0))).trans ((e29 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e138 x0).symm : (op (op x0 x0) x0) = (d10 x0)))
  have e140 : ∀ (x0 : M), (d9 (d10 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d9 h)) (e138 x0)) : (d9 (d10 x0)) = (d9 (op (op x0 x0) x0))).trans ((e134 x0 x0) : (d9 (op (op x0 x0) x0)) = x0))
  have e143 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d10 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e140 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d9 (d10 x1)))).trans ((e132 x0 (d10 x1)) : (op (op x0 x0) (d9 (d10 x1))) = (d10 x1)))
  have e145 : ∀ (x0 x1 : M), (d10 (op (d1 x0 x1) x1)) = x0 := fun x0 x1 => (((e139 (op (d1 x0 x1) x1)).symm : (d10 (op (d1 x0 x1) x1)) = (d8 (op (d1 x0 x1) x1))).trans ((e114 x0 x1) : (d8 (op (d1 x0 x1) x1)) = x0))
  have e148 : ∀ (x1 x2 : M), (d1 (d10 (op x2 x1)) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d10 (op h x1))) (fun (h : M) => ⟨(d1 h x1), (e145 h x1)⟩) (d1 (d10 (op x2 x1)) x1) x2 (e145 (d10 (op x2 x1)) x1)
  have e149 : ∀ (x0 x1 : M), (d1 (d10 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e148 x1 x0) : (d1 (d10 (op x0 x1)) x1) = x0)
  have e150 : ∀ (x0 x1 : M), (d10 (op x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d10 (op h x1))) (e11 x0 x1).symm) : (d10 (op x0 x1)) = (d10 (op (d1 (i1 x0 x1) x1) x1))).trans ((e145 (i1 x0 x1) x1) : (d10 (op (d1 (i1 x0 x1) x1) x1)) = (i1 x0 x1)))
  have e155 : ∀ (x0 : M), (d1 (d10 (d10 x0)) x0) = (op x0 x0) := fun x0 => (((((((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e139 x0).symm) : (d1 (d10 (d10 x0)) x0) = (d1 (d10 (d8 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e108 x0).symm) : (d1 (d10 (d8 x0)) x0) = (d1 (d10 (d6 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e77 x0).symm) : (d1 (d10 (d6 x0)) x0) = (d1 (d10 (d4 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e41 x0).symm) : (d1 (d10 (d4 x0)) x0) = (d1 (d10 (d3 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 (d10 h) x0)) (e29 x0).symm) : (d1 (d10 (d3 x0)) x0) = (d1 (d10 (op (op x0 x0) x0)) x0))).trans ((e149 (op x0 x0) x0) : (d1 (d10 (op (op x0 x0) x0)) x0) = (op x0 x0)))
  have e156 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (d10 x1) (d9 x1)) := fun x0 x1 => (((e149 (op x0 x0) (d9 x1)).symm : (op x0 x0) = (d1 (d10 (op (op x0 x0) (d9 x1))) (d9 x1))).trans ((congrArg (fun (h : M) => (d1 (d10 h) (d9 x1))) (e132 x0 x1)) : (d1 (d10 (op (op x0 x0) (d9 x1))) (d9 x1)) = (d1 (d10 x1) (d9 x1))))
  have e157 : ∀ (x0 x1 : M), (d9 (i1 x0 x1)) = (op x0 x1) := fun x0 x1 => (((e127 (i1 x0 x1) x1).symm : (d9 (i1 x0 x1)) = (op (d1 (i1 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e11 x0 x1)) : (op (d1 (i1 x0 x1) x1) x1) = (op x0 x1)))
  have e165 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e155 x0).symm : (op x0 x0) = (d1 (d10 (d10 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 (d10 (d10 x0)) h)) (e140 x0).symm) : (d1 (d10 (d10 x0)) x0) = (d1 (d10 (d10 x0)) (d9 (d10 x0))))).trans ((e156 x1 (d10 x0)).symm : (d1 (d10 (d10 x0)) (d9 (d10 x0))) = (op x1 x1)))
  have e172 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 x1) := fun x0 x1 => ((((e165 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e143 x1 (op x1 x1)) : (op (op x1 x1) (op x1 x1)) = (d10 (op x1 x1)))).trans ((e150 x1 x1) : (d10 (op x1 x1)) = (i1 x1 x1)))
  have e173 : ∀ (x0 x1 : M), (i1 x0 x0) = (i1 x1 x1) := fun x0 x1 => ((((e150 x0 x0).symm : (i1 x0 x0) = (d10 (op x0 x0))).trans ((congrArg (fun (h : M) => (d10 h)) (e165 x1 x0).symm) : (d10 (op x0 x0)) = (d10 (op x1 x1)))).trans ((e150 x1 x1) : (d10 (op x1 x1)) = (i1 x1 x1)))
  have e175 : ∀ (x0 x1 : M), (op (i1 x0 x0) x1) = (d10 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e172 x0 x0).symm) : (op (i1 x0 x0) x1) = (op (op x0 x0) x1)).trans ((e143 x0 x1) : (op (op x0 x0) x1) = (d10 x1)))
  have e178 : ∀ (x0 x1 : M), (d1 (i1 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e173 x1 x0).symm) : (d1 (i1 x0 x0) x1) = (d1 (i1 x1 x1) x1)).trans ((e11 x1 x1) : (d1 (i1 x1 x1) x1) = x1))
  have e183 : ∀ (x0 x1 : M), (op x0 x0) = (d10 (i1 x1 x1)) := fun x0 x1 => (((e165 (i1 x1 x1) x0).symm : (op x0 x0) = (op (i1 x1 x1) (i1 x1 x1))).trans ((e175 x1 (i1 x1 x1)) : (op (i1 x1 x1) (i1 x1 x1)) = (d10 (i1 x1 x1))))
  have e194 : ∀ (x0 : M), (d10 (i1 x0 x0)) = (i1 x0 x0) := fun x0 => ((((((e175 x0 (i1 x0 x0)).symm : (d10 (i1 x0 x0)) = (op (i1 x0 x0) (i1 x0 x0))).trans ((e155 (i1 x0 x0)).symm : (op (i1 x0 x0) (i1 x0 x0)) = (d1 (d10 (d10 (i1 x0 x0))) (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (d1 (d10 h) (i1 x0 x0))) (e183 x0 x0).symm) : (d1 (d10 (d10 (i1 x0 x0))) (i1 x0 x0)) = (d1 (d10 (op x0 x0)) (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 x0))) (e150 x0 x0)) : (d1 (d10 (op x0 x0)) (i1 x0 x0)) = (d1 (i1 x0 x0) (i1 x0 x0)))).trans ((e178 x0 (i1 x0 x0)) : (d1 (i1 x0 x0) (i1 x0 x0)) = (i1 x0 x0)))
  have e202 : ∀ (x0 : M), (op x0 x0) = (i1 x0 x0) := fun x0 => ((((e157 x0 x0).symm : (op x0 x0) = (d9 (i1 x0 x0))).trans ((congrArg (fun (h : M) => (d9 h)) (e194 x0).symm) : (d9 (i1 x0 x0)) = (d9 (d10 (i1 x0 x0))))).trans ((e140 (i1 x0 x0)) : (d9 (d10 (i1 x0 x0))) = (i1 x0 x0)))
  have e765 : ∀ (x0 x1 : M), (op (d9 x0) (op x0 (i1 x1 x1))) = (d1 (d9 x0) x1) := fun x0 x1 => (((((((((congrArg (fun (h : M) => (op (d9 x0) (op x0 h))) (e202 x1).symm) : (op (d9 x0) (op x0 (i1 x1 x1))) = (op (d9 x0) (op x0 (op x1 x1)))).trans ((congrArg (fun (h : M) => (op h (op x0 (op x1 x1)))) (e117 x0).symm) : (op (d9 x0) (op x0 (op x1 x1))) = (op (d7 x0) (op x0 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op h (op x0 (op x1 x1)))) (e86 x0).symm) : (op (d7 x0) (op x0 (op x1 x1))) = (op (d5 x0) (op x0 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op h (op x0 (op x1 x1)))) (e53 x0).symm) : (op (d5 x0) (op x0 (op x1 x1))) = (op (d2 x0) (op x0 (op x1 x1))))).trans ((e26 x0 x1) : (op (d2 x0) (op x0 (op x1 x1))) = (d1 (d2 x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e53 x0)) : (d1 (d2 x0) x1) = (d1 (d5 x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e86 x0)) : (d1 (d5 x0) x1) = (d1 (d7 x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e117 x0)) : (d1 (d7 x0) x1) = (d1 (d9 x0) x1)))
  have e771 : ∀ (x0 : M), (i1 x0 x0) = x0 := fun x0 => (((((((((((e194 x0).symm : (i1 x0 x0) = (d10 (i1 x0 x0))).trans ((e175 x0 (i1 x0 x0)).symm : (d10 (i1 x0 x0)) = (op (i1 x0 x0) (i1 x0 x0)))).trans ((congrArg (fun (h : M) => (op (i1 x0 x0) h)) (e194 x0).symm) : (op (i1 x0 x0) (i1 x0 x0)) = (op (i1 x0 x0) (d10 (i1 x0 x0))))).trans ((congrArg (fun (h : M) => (op h (d10 (i1 x0 x0)))) (e202 x0).symm) : (op (i1 x0 x0) (d10 (i1 x0 x0))) = (op (op x0 x0) (d10 (i1 x0 x0))))).trans ((congrArg (fun (h : M) => (op h (d10 (i1 x0 x0)))) (e157 x0 x0).symm) : (op (op x0 x0) (d10 (i1 x0 x0))) = (op (d9 (i1 x0 x0)) (d10 (i1 x0 x0))))).trans ((congrArg (fun (h : M) => (op (d9 (i1 x0 x0)) h)) (e175 x0 (i1 x0 x0)).symm) : (op (d9 (i1 x0 x0)) (d10 (i1 x0 x0))) = (op (d9 (i1 x0 x0)) (op (i1 x0 x0) (i1 x0 x0))))).trans ((e765 (i1 x0 x0) x0) : (op (d9 (i1 x0 x0)) (op (i1 x0 x0) (i1 x0 x0))) = (d1 (d9 (i1 x0 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e157 x0 x0)) : (d1 (d9 (i1 x0 x0)) x0) = (d1 (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e202 x0)) : (d1 (op x0 x0) x0) = (d1 (i1 x0 x0) x0))).trans ((e178 x0 x0) : (d1 (i1 x0 x0) x0) = x0))
  have e795 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e771 x0).symm : x0 = (i1 x0 x0)).trans ((e173 x0 x1) : (i1 x0 x0) = (i1 x1 x1))).trans ((e771 x1) : (i1 x1 x1) = x1))
  intro ua ub
  exact (e795 ua ua).symm.trans (e795 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x0 x0) x0) (op x2 x2))) x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) (op (op x0 x2) x2)) x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) (op (op x0 x2) x2)) x2)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) (op (op c900 c911) c911)) = (op (op c910 c901) (op (op c901 c911) c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) (op (op x1 x2) x2)) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) (op (op x1 x2) x2)) x2)) = x1)
    have s2_4 : (op (op c910 c900) (op (op c900 c911) c911)) = (op (op c910 c901) (op (op c901 c911) c911)) := (hyp : (op (op c910 c900) (op (op c900 c911) c911)) = (op (op c910 c901) (op (op c901 c911) c911)))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op (op (op c910 c900) (op (op c900 c911) c911)) c911))).trans ((congrArg (fun (h : M) => (op c910 (op h c911))) s2_4) : (op c910 (op (op (op c910 c900) (op (op c900 c911) c911)) c911)) = (op c910 (op (op (op c910 c901) (op (op c901 c911) c911)) c911)))).trans ((s2_3 c910 c901 c911) : (op c910 (op (op (op c910 c901) (op (op c901 c911) c911)) c911)) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i1 x3 x1 x2)) (op (op (i1 x3 x1 x2) x2) x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x0 x2) x2))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x0 x2) x2))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 x0) (op (op x0 x2) x2)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 x0) (op (op x0 x2) x2)) x1 x2) x0 (e2 x1 x2 (op (op x1 x0) (op (op x0 x2) x2)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) (op (op x1 x2) x2)) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) (op (op x1 x2) x2)) x2)) = x1)
  have e10 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op (op x1 x2) x2)) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op x0 x1) (op (op x1 x2) x2)) x0 x2) = x1)
  have e21 : ∀ (x0 x2 x3 : M), (op (op x0 (i1 x3 x0 x2)) (op (op (i1 x3 x0 x2) x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op x0 h) (op (op h x2) x2)), (e10 x0 h x2)⟩) (op (op x0 (i1 x3 x0 x2)) (op (op (i1 x3 x0 x2) x2) x2)) x3 (e10 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 x0) (op (op x0 x2) x2)) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op (op x0 x2) x2)), fun x0 x1 x2 => rfl⟩
  have e23 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x1 x2) x2)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e22 x1 x0 x2).symm : (op (op x0 x1) (op (op x1 x2) x2)) = (d1 x1 x0 x2))
  have e24 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e22 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 x0) (op (op x0 x2) x2)) x1 x2)).trans ((e10 x1 x0 x2) : (i1 (op (op x1 x0) (op (op x0 x2) x2)) x1 x2) = x0))
  have e25 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e22 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op x1 (i1 x0 x1 x2)) (op (op (i1 x0 x1 x2) x2) x2))).trans ((e21 x1 x2 x0) : (op (op x1 (i1 x0 x1 x2)) (op (op (i1 x0 x1 x2) x2) x2)) = x0))
  have e41 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e23 x0 x1 x2).symm) : (op x0 (op (d1 x1 x0 x2) x2)) = (op x0 (op (op (op x0 x1) (op (op x1 x2) x2)) x2))).trans ((e8 x0 x1 x2) : (op x0 (op (op (op x0 x1) (op (op x1 x2) x2)) x2)) = x1))
  have e42 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0 x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0 x2) x2), (e41 x0 h x2)⟩) (op (d1 (op x0 x3) x0 x2) x2) x3 (e41 x0 (op x0 x3) x2)
  obtain ⟨d2, e43⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x0) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x0), fun x0 x1 => rfl⟩
  have e45 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e43 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0 x1) x1))).trans ((e41 x0 x1 x1) : (op x0 (op (d1 x1 x0 x1) x1)) = x1))
  have e46 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e43 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0 (op x0 x1)) (op x0 x1))).trans ((e42 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0 (op x0 x1)) (op x0 x1)) = x1))
  have e47 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0 x2) x2) = x1 := fun x0 x1 x2 => ((e42 x0 x2 x1) : (op (d1 (op x0 x1) x0 x2) x2) = x1)
  have e48 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 x2)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x2))) (fun (h : M) => ⟨(d1 h x0 x2), (e41 x0 h x2)⟩) (d1 (op x0 (op x3 x2)) x0 x2) x3 (e41 x0 (op x0 (op x3 x2)) x2)
  have e49 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x2)) x0 x2) = x1 := fun x0 x1 x2 => ((e48 x0 x2 x1) : (d1 (op x0 (op x1 x2)) x0 x2) = x1)
  have e52 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e25 x1 x0 x2).symm) : (op x0 (op x1 x2)) = (op x0 (op (d1 (i1 x1 x0 x2) x0 x2) x2))).trans ((e41 x0 (i1 x1 x0 x2) x2) : (op x0 (op (d1 (i1 x1 x0 x2) x0 x2) x2)) = (i1 x1 x0 x2)))
  have e63 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e46 x1 (op (d1 x0 x1 x2) x2)).symm : (op (d1 x0 x1 x2) x2) = (d2 (op x1 (op (d1 x0 x1 x2) x2)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e41 x1 x0 x2)) : (d2 (op x1 (op (d1 x0 x1 x2) x2)) x1) = (d2 x0 x1)))
  have e77 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 x0) x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 x0) x1 x2))) (e47 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 x0) x1 x2)) = (d2 (op (d1 (op x1 x0) x1 x2) x2) (d1 (op x1 x0) x1 x2))).trans ((e46 (d1 (op x1 x0) x1 x2) x2) : (d2 (op (d1 (op x1 x0) x1 x2) x2) (d1 (op x1 x0) x1 x2)) = x2))
  have e82 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1 x2) (op x1 x0) x2) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x0) x2)) (e23 x1 x0 x2).symm) : (d1 (d1 x0 x1 x2) (op x1 x0) x2) = (d1 (op (op x1 x0) (op (op x0 x2) x2)) (op x1 x0) x2)).trans ((e49 (op x1 x0) (op x0 x2) x2) : (d1 (op (op x1 x0) (op (op x0 x2) x2)) (op x1 x0) x2) = (op x0 x2)))
  have e98 : ∀ (x0 x1 x2 : M), (i1 x0 x1 (d2 x2 x0)) = (op x1 x2) := fun x0 x1 x2 => (((e52 x1 x0 (d2 x2 x0)).symm : (i1 x0 x1 (d2 x2 x0)) = (op x1 (op x0 (d2 x2 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e45 x0 x2)) : (op x1 (op x0 (d2 x2 x0))) = (op x1 x2)))
  have e110 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x3 x2) = (op x3 (d2 x0 x1)) := fun x0 x1 x2 x3 => (((e52 x3 (d1 x0 x1 x2) x2).symm : (i1 (d1 x0 x1 x2) x3 x2) = (op x3 (op (d1 x0 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x3 h)) (e63 x0 x1 x2)) : (op x3 (op (d1 x0 x1 x2) x2)) = (op x3 (d2 x0 x1))))
  have e114 : ∀ (x0 x1 x3 : M), (d1 (op x1 x0) x1 (d2 x0 x3)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op x1 x0) x1 h), (e77 x0 x1 h)⟩) (d1 (op x1 x0) x1 (d2 x0 x3)) x3 (e77 x0 x1 (d2 x0 x3))
  obtain ⟨d3, e115⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x0 x1) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 x1) x0 x0), fun x0 x1 => rfl⟩
  have e117 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e115 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x1 x0) x1 x1))).trans ((e77 x0 x1 x1) : (d2 x0 (d1 (op x1 x0) x1 x1)) = x1))
  have e118 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e115 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1))).trans ((e114 x0 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e120 : ∀ (x0 x1 x2 x3 : M), (d2 (op x0 x1) (d1 (i1 x0 x2 x1) x2 x3)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 (op x0 x1) (d1 h x2 x3))) (e52 x2 x0 x1).symm) : (d2 (op x0 x1) (d1 (i1 x0 x2 x1) x2 x3)) = (d2 (op x0 x1) (d1 (op x2 (op x0 x1)) x2 x3))).trans ((e77 (op x0 x1) x2 x3) : (d2 (op x0 x1) (d1 (op x2 (op x0 x1)) x2 x3)) = x3))
  have e124 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e117 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e45 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e130 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x0 x2) = (d3 x2 x1) := fun x0 x1 x2 => (((e118 x1 (d1 (op x0 x1) x0 x2)).symm : (d1 (op x0 x1) x0 x2) = (d3 (d2 x1 (d1 (op x0 x1) x0 x2)) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e77 x1 x0 x2)) : (d3 (d2 x1 (d1 (op x0 x1) x0 x2)) x1) = (d3 x2 x1)))
  have e180 : ∀ (x0 x1 x2 : M), (d1 x0 (d3 x1 x0) x2) = (d3 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d3 x1 x0) x2)) (e124 x1 x0).symm) : (d1 x0 (d3 x1 x0) x2) = (d1 (op (d3 x1 x0) x1) (d3 x1 x0) x2)).trans ((e130 (d3 x1 x0) x1 x2) : (d1 (op (d3 x1 x0) x1) (d3 x1 x0) x2) = (d3 x2 x1)))
  have e296 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (op x2 x0) x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x2 x0) x1)) (e82 x0 x2 x1).symm) : (i1 (op x0 x1) (op x2 x0) x1) = (i1 (d1 (d1 x0 x2 x1) (op x2 x0) x1) (op x2 x0) x1)).trans ((e24 (d1 x0 x2 x1) (op x2 x0) x1) : (i1 (d1 (d1 x0 x2 x1) (op x2 x0) x1) (op x2 x0) x1) = (d1 x0 x2 x1)))
  have e301 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 (d3 x0 x1) x2) x1 x2) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d1 x0 (d3 x0 x1) x2) h x2)) (e124 x0 x1).symm) : (d1 (d1 x0 (d3 x0 x1) x2) x1 x2) = (d1 (d1 x0 (d3 x0 x1) x2) (op (d3 x0 x1) x0) x2)).trans ((e82 x0 (d3 x0 x1) x2) : (d1 (d1 x0 (d3 x0 x1) x2) (op (d3 x0 x1) x0) x2) = (op x0 x2)))
  have e324 : ∀ (x0 x1 x2 x4 : M), (d1 (i1 x0 x2 x1) x2 (d2 (op x0 x1) x4)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (d2 (op x0 x1) h)) (fun (h : M) => ⟨(d1 (i1 x0 x2 x1) x2 h), (e120 x0 x1 x2 h)⟩) (d1 (i1 x0 x2 x1) x2 (d2 (op x0 x1) x4)) x4 (e120 x0 x1 x2 (d2 (op x0 x1) x4))
  obtain ⟨d4, e325⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (d1 (i1 x1 x0 x2) x0 x0) := ⟨fun x0 x1 x2 => (d1 (i1 x1 x0 x2) x0 x0), fun x0 x1 x2 => rfl⟩
  have e327 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) (d4 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 x1) h)) (e325 x2 x0 x1)) : (d2 (op x0 x1) (d4 x2 x0 x1)) = (d2 (op x0 x1) (d1 (i1 x0 x2 x1) x2 x2))).trans ((e120 x0 x1 x2 x2) : (d2 (op x0 x1) (d1 (i1 x0 x2 x1) x2 x2)) = x2))
  have e328 : ∀ (x0 x1 x2 : M), (d4 (d2 (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => (((e325 (d2 (op x0 x1) x2) x0 x1) : (d4 (d2 (op x0 x1) x2) x0 x1) = (d1 (i1 x0 (d2 (op x0 x1) x2) x1) (d2 (op x0 x1) x2) (d2 (op x0 x1) x2))).trans ((e324 x0 x1 (d2 (op x0 x1) x2) x2) : (d1 (i1 x0 (d2 (op x0 x1) x2) x1) (d2 (op x0 x1) x2) (d2 (op x0 x1) x2)) = x2))
  have e342 : ∀ (x0 x1 x2 : M), (d3 x0 (op x1 x2)) = (d4 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (op x1 x2))) (e327 x1 x2 x0).symm) : (d3 x0 (op x1 x2)) = (d3 (d2 (op x1 x2) (d4 x0 x1 x2)) (op x1 x2))).trans ((e118 (op x1 x2) (d4 x0 x1 x2)) : (d3 (d2 (op x1 x2) (d4 x0 x1 x2)) (op x1 x2)) = (d4 x0 x1 x2)))
  have e356 : ∀ (x0 x1 : M), (d4 x0 x1 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1 x0)) (e46 x1 x0).symm) : (d4 x0 x1 x0) = (d4 (d2 (op x1 x0) x1) x1 x0)).trans ((e328 x1 x0 x1) : (d4 (d2 (op x1 x0) x1) x1 x0) = x1))
  have e363 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = (d4 x3 x0 x2) := fun x0 x1 x2 x3 => (((e328 x0 x2 (d1 (i1 x0 x1 x2) x1 x3)).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d4 (d2 (op x0 x2) (d1 (i1 x0 x1 x2) x1 x3)) x0 x2)).trans ((congrArg (fun (h : M) => (d4 h x0 x2)) (e120 x0 x2 x1 x3)) : (d4 (d2 (op x0 x2) (d1 (i1 x0 x1 x2) x1 x3)) x0 x2) = (d4 x3 x0 x2)))
  have e548 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1 x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1 x0)) (e180 x1 x1 x0).symm) : (d1 (d3 x0 x1) x1 x0) = (d1 (d1 x1 (d3 x1 x1) x0) x1 x0)).trans ((e301 x1 x1 x0) : (d1 (d1 x1 (d3 x1 x1) x0) x1 x0) = (op x1 x0)))
  have e559 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 (d3 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e548 x1 x0).symm) : (op (op x0 x1) x1) = (op (d1 (d3 x1 x0) x0 x1) x1)).trans ((e63 (d3 x1 x0) x0 x1) : (op (d1 (d3 x1 x0) x0 x1) x1) = (d2 (d3 x1 x0) x0)))
  have e560 : ∀ (x0 x1 : M), (d1 x0 x1 (d2 x1 x0)) = (op x1 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1 (d2 x1 x0))) (e118 x1 x0).symm) : (d1 x0 x1 (d2 x1 x0)) = (d1 (d3 (d2 x1 x0) x1) x1 (d2 x1 x0))).trans ((e548 (d2 x1 x0) x1) : (d1 (d3 (d2 x1 x0) x1) x1 (d2 x1 x0)) = (op x1 (d2 x1 x0))))
  have e608 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0 x1) = (d3 x1 x0) := fun x0 x1 => ((((e52 x0 (op x0 x1) x1).symm : (i1 (op x0 x1) x0 x1) = (op x0 (op (op x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e559 x0 x1)) : (op x0 (op (op x0 x1) x1)) = (op x0 (d2 (d3 x1 x0) x0)))).trans ((e45 x0 (d3 x1 x0)) : (op x0 (d2 (d3 x1 x0) x0)) = (d3 x1 x0)))
  have e636 : ∀ (x0 x1 : M), (i1 x0 x1 (d2 x0 x1)) = (d3 (d2 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1 (d2 x0 x1))) (e45 x1 x0).symm) : (i1 x0 x1 (d2 x0 x1)) = (i1 (op x1 (d2 x0 x1)) x1 (d2 x0 x1))).trans ((e608 x1 (d2 x0 x1)) : (i1 (op x1 (d2 x0 x1)) x1 (d2 x0 x1)) = (d3 (d2 x0 x1) x1)))
  have e796 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e98 x0 x0 x0).symm : (op x0 x0) = (i1 x0 x0 (d2 x0 x0))).trans ((e636 x0 x0) : (i1 x0 x0 (d2 x0 x0)) = (d3 (d2 x0 x0) x0))).trans ((e118 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e808 : ∀ (x0 x1 : M), (i1 x0 x1 x0) = (op x1 x0) := fun x0 x1 => (((e52 x1 x0 x0).symm : (i1 x0 x1 x0) = (op x1 (op x0 x0))).trans ((congrArg (fun (h : M) => (op x1 h)) (e796 x0)) : (op x1 (op x0 x0)) = (op x1 x0)))
  have e821 : ∀ (x0 x1 : M), (i1 x0 (op x1 x0) x0) = (d1 x0 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x1 x0) x0)) (e796 x0).symm) : (i1 x0 (op x1 x0) x0) = (i1 (op x0 x0) (op x1 x0) x0)).trans ((e296 x0 x0 x1) : (i1 (op x0 x0) (op x1 x0) x0) = (d1 x0 x1 x0)))
  have e876 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d1 x1 x0 x1) := fun x0 x1 => (((e808 x1 (op x0 x1)).symm : (op (op x0 x1) x1) = (i1 x1 (op x0 x1) x1)).trans ((e821 x1 x0) : (i1 x1 (op x0 x1) x1) = (d1 x1 x0 x1)))
  have e900 : ∀ (x0 x1 : M), (op (op x0 x1) (d2 x1 x0)) = x0 := fun x0 x1 => ((((((e110 x1 x0 x1 (op x0 x1)).symm : (op (op x0 x1) (d2 x1 x0)) = (i1 (d1 x1 x0 x1) (op x0 x1) x1)).trans ((congrArg (fun (h : M) => (i1 h (op x0 x1) x1)) (e876 x0 x1).symm) : (i1 (d1 x1 x0 x1) (op x0 x1) x1) = (i1 (op (op x0 x1) x1) (op x0 x1) x1))).trans ((e608 (op x0 x1) x1) : (i1 (op (op x0 x1) x1) (op x0 x1) x1) = (d3 x1 (op x0 x1)))).trans ((e342 x1 x0 x1) : (d3 x1 (op x0 x1)) = (d4 x1 x0 x1))).trans ((e356 x1 x0) : (d4 x1 x0 x1) = x0))
  have e907 : ∀ (x0 x1 : M), (op (i1 x0 x0 x1) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e52 x0 x0 x1).symm) : (op (i1 x0 x0 x1) x1) = (op (op x0 (op x0 x1)) x1)).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e46 x0 x1).symm) : (op (op x0 (op x0 x1)) x1) = (op (op x0 (op x0 x1)) (d2 (op x0 x1) x0)))).trans ((e900 x0 (op x0 x1)) : (op (op x0 (op x0 x1)) (d2 (op x0 x1) x0)) = x0))
  have e949 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i1 x0 x0 x1))) (e907 x0 x1).symm) : (d2 x0 (i1 x0 x0 x1)) = (d2 (op (i1 x0 x0 x1) x1) (i1 x0 x0 x1))).trans ((e46 (i1 x0 x0 x1) x1) : (d2 (op (i1 x0 x0 x1) x1) (i1 x0 x0 x1)) = x1))
  have e998 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((((congrArg (fun (h : M) => (op x0 h)) (e949 x0 x1).symm) : (op x0 x1) = (op x0 (d2 x0 (i1 x0 x0 x1)))).trans ((e560 (i1 x0 x0 x1) x0).symm : (op x0 (d2 x0 (i1 x0 x0 x1))) = (d1 (i1 x0 x0 x1) x0 (d2 x0 (i1 x0 x0 x1))))).trans ((congrArg (fun (h : M) => (d1 (i1 x0 x0 x1) x0 h)) (e949 x0 x1)) : (d1 (i1 x0 x0 x1) x0 (d2 x0 (i1 x0 x0 x1))) = (d1 (i1 x0 x0 x1) x0 x1))).trans ((e363 x0 x0 x1 x1) : (d1 (i1 x0 x0 x1) x0 x1) = (d4 x1 x0 x1))).trans ((e356 x1 x0) : (d4 x1 x0 x1) = x0))
  have e1001 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e998 x0 (d2 x1 x0)).symm : x0 = (op x0 (d2 x1 x0))).trans ((e45 x0 x1) : (op x0 (d2 x1 x0)) = x1))
  intro ua ub
  exact (e1001 ua ua).symm.trans (e1001 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) (op (op x0 x2) x2)) x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite

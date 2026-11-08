import Mathlib

namespace MDLab.Vet4

set_option maxHeartbeats 400000 in
theorem test_cstat {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (y * x)) : ((x * y) * z) = (x * z) := by
  have lc : ∀ a b c : M, a * b = a * c ↔ b = c := fun a b c =>
    ⟨fun h => (hl a (a * b)).unique rfl h.symm, fun h => congrArg (a * ·) h⟩
  have rc : ∀ a b c : M, b * a = c * a ↔ b = c := fun a b c =>
    ⟨fun h => (hr a (b * a)).unique rfl h.symm, fun h => congrArg (· * a) h⟩
  have hel : ∀ a : M, e * a = a := fun a => (he a).1
  have her : ∀ a : M, a * e = a := fun a => (he a).2
  have lx : ∀ a b : M, a * b = a ↔ b = e := fun a b =>
    ⟨fun h => (lc a b e).1 (h.trans (her a).symm), fun h => by rw [h]; exact her a⟩
  have lx' : ∀ a b : M, a = a * b ↔ b = e := fun a b =>
    ⟨fun h => (lx a b).1 h.symm, fun h => by rw [h]; exact (her a).symm⟩
  have rx : ∀ a b : M, a * b = b ↔ a = e := fun a b =>
    ⟨fun h => (rc b a e).1 (h.trans (hel b).symm), fun h => by rw [h]; exact hel b⟩
  have rx' : ∀ a b : M, b = a * b ↔ a = e := fun a b =>
    ⟨fun h => (rx a b).1 h.symm, fun h => by rw [h]; exact (hel b).symm⟩
  first
    | (simp_all [lc, rc, hel, her, lx, lx', rx, rx']; done)
    | (simp_all [lc, rc, hel, her, lx, lx', rx, rx']; grind)
    | (subst_vars; simp_all [lc, rc, hel, her, lx, lx', rx, rx']; done)
    | grind [lc, rc, hel, her, lx, lx', rx, rx']
    | (aesop; done)

#print axioms MDLab.Vet4.test_cstat

end MDLab.Vet4

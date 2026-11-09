import Mathlib

namespace MDLab.Ext3

set_option maxHeartbeats 400000 in
theorem e_3c829fe6fd78 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * y) = (x * x)) : x = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_f25a4ba2153a {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * y) = (x * y)) : ((x * y) * x) = (x * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_a711917939ca {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * y) = (x * y)) : (x * (x * y)) = y := by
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

set_option maxHeartbeats 400000 in
theorem e_d535b3aa54eb {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * y) = (x * y)) : (x * (y * x)) = (y * (x * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_c8c62cd781fa {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * y) = (x * y)) : (x * y) = y := by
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

set_option maxHeartbeats 400000 in
theorem e_71c4af902782 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * y)) : ((x * y) * x) = (x * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_60af2d261fc3 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * y)) : ((y * x) * x) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_d7d43b4a50b3 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * y)) : (x * (x * y)) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_1f5ce1911be2 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * y)) : (x * (y * x)) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_002ffb4e785e {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * y)) : (x * y) = y := by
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

set_option maxHeartbeats 400000 in
theorem e_6d56a6b5e617 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * y)) : (x * y) = (y * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_32b696b86096 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : (((x * y) * x) * x) = (y * (x * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_466c21167461 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : (((x * y) * y) * x) = (y * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_5a5f7e5e038d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : ((x * x) * x) = (x * (x * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_09ab63607464 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : ((x * x) * y) = (y * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_6cc5da503c22 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : ((x * y) * (x * y)) = (y * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_afe990301cda {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : ((x * y) * x) = (x * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_4bb5b4bc4f68 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : ((x * y) * x) = (y * (x * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_27df4fccc9e8 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : ((x * y) * y) = (x * (y * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_4cc543dbf554 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : ((x * y) * x) = (y * x)) : ((x * y) * z) = (x * (y * z)) := by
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

set_option maxHeartbeats 400000 in
theorem e_88755f01dd85 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : ((y * x) * x) = (x * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_ad179e85d1e6 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : (x * (x * y)) = (x * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_4bc6b14ef7b4 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (y * x)) : (x * (y * x)) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_c7b1e91a5e01 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * y) = (x * y)) : x = (x * (y * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_401709bd560c {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * y) = (x * y)) : x = (y * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_9351341dd053 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : ((x * y) * z) = (y * z)) : ((x * y) * z) = (y * (z * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_afb44fa98e67 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : ((x * y) * z) = (y * z)) : (x * y) = (y * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_21bc4e6fc3d1 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * (x * y))) : ((x * y) * x) = x := by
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

set_option maxHeartbeats 400000 in
theorem e_db8772d297d0 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * x) * y) = (x * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_765f7ae6109e {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * y) * y) = (x * (y * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_a33753aba436 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * y) * y) = (y * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_f4d56b9a2721 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * y) * y) = (y * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_52bcd44756bb {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((y * x) * y) = x := by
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

set_option maxHeartbeats 400000 in
theorem e_e89d6563ca98 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((y * x) * y) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_ddc661c7df6b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((y * x) * y) = (y * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_e2b33f51ad7d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (x * (y * (y * y))) := by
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

set_option maxHeartbeats 400000 in
theorem e_3c9332f4c982 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_db5121af69c0 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * (y * (x * y))) := by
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

set_option maxHeartbeats 400000 in
theorem e_8922b3eae6b1 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * (y * y)) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_8d78665d9f74 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * x) = (y * (x * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_3a6a885dfb21 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = x := by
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

set_option maxHeartbeats 400000 in
theorem e_9b2ee1ff011a {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_324f9b5b6b04 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = (y * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_d4cb9f066fe8 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = (y * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_fba9066fab6b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * x) * x) = (y * (x * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_dc16f93844cd {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * x) * y) = (y * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_3edd8d4dd97b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * y) * x) = x := by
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

set_option maxHeartbeats 400000 in
theorem e_baf9ecf39b05 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * y) * x) = (y * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_8afd7577d510 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * y) * x) = (y * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_3ea9ec22c411 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * y) * y) = y := by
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

set_option maxHeartbeats 400000 in
theorem e_cce47ed779ee {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (x * (y * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_acd7759e94aa {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (y * ((x * y) * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_a66e9d3f713f {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (y * ((y * x) * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_e1ea66acd3b5 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (y * ((y * y) * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_307bb29fc7b2 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (y * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_ae200191e20d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (y * (y * (x * y))) := by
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

set_option maxHeartbeats 400000 in
theorem e_a3c204ca93bc {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * (y * y)) = (y * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_2ad409b76c40 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * (y * y)) = (y * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_cf785c9981a5 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * x) = (y * (x * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_ced3cc95bd2d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * y) = (y * (x * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_dcc7a60c6e30 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : y = (y * (y * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_2047fe1ebe53 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * x)) = (x * y)) : ((x * y) * x) = y := by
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

set_option maxHeartbeats 400000 in
theorem e_c735ed1992a6 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * x)) = (x * y)) : ((y * x) * x) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_45401c77c3c6 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * x)) = (y * x)) : ((x * y) * x) = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_0f605e38c222 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : x = (x * (y * y)) := by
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

set_option maxHeartbeats 400000 in
theorem e_faa5277c5679 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : x = (x * y) := by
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

set_option maxHeartbeats 400000 in
theorem e_bf068e10c381 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : x = (y * (y * x)) := by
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

set_option maxHeartbeats 400000 in
theorem e_100b7c7a2671 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : x = (y * x) := by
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

set_option maxHeartbeats 400000 in
theorem e_ca96e011231f {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : (x * (y * z)) = (x * y)) : (x * (y * z)) = (x * (z * y)) := by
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

#print axioms MDLab.Ext3.e_3c829fe6fd78
#print axioms MDLab.Ext3.e_f25a4ba2153a
#print axioms MDLab.Ext3.e_a711917939ca
#print axioms MDLab.Ext3.e_d535b3aa54eb
#print axioms MDLab.Ext3.e_c8c62cd781fa
#print axioms MDLab.Ext3.e_71c4af902782
#print axioms MDLab.Ext3.e_60af2d261fc3
#print axioms MDLab.Ext3.e_d7d43b4a50b3
#print axioms MDLab.Ext3.e_1f5ce1911be2
#print axioms MDLab.Ext3.e_002ffb4e785e
#print axioms MDLab.Ext3.e_6d56a6b5e617
#print axioms MDLab.Ext3.e_32b696b86096
#print axioms MDLab.Ext3.e_466c21167461
#print axioms MDLab.Ext3.e_5a5f7e5e038d
#print axioms MDLab.Ext3.e_09ab63607464
#print axioms MDLab.Ext3.e_6cc5da503c22
#print axioms MDLab.Ext3.e_afe990301cda
#print axioms MDLab.Ext3.e_4bb5b4bc4f68
#print axioms MDLab.Ext3.e_27df4fccc9e8
#print axioms MDLab.Ext3.e_4cc543dbf554
#print axioms MDLab.Ext3.e_88755f01dd85
#print axioms MDLab.Ext3.e_ad179e85d1e6
#print axioms MDLab.Ext3.e_4bc6b14ef7b4
#print axioms MDLab.Ext3.e_c7b1e91a5e01
#print axioms MDLab.Ext3.e_401709bd560c
#print axioms MDLab.Ext3.e_9351341dd053
#print axioms MDLab.Ext3.e_afb44fa98e67
#print axioms MDLab.Ext3.e_21bc4e6fc3d1
#print axioms MDLab.Ext3.e_db8772d297d0
#print axioms MDLab.Ext3.e_765f7ae6109e
#print axioms MDLab.Ext3.e_a33753aba436
#print axioms MDLab.Ext3.e_f4d56b9a2721
#print axioms MDLab.Ext3.e_52bcd44756bb
#print axioms MDLab.Ext3.e_e89d6563ca98
#print axioms MDLab.Ext3.e_ddc661c7df6b
#print axioms MDLab.Ext3.e_e2b33f51ad7d
#print axioms MDLab.Ext3.e_3c9332f4c982
#print axioms MDLab.Ext3.e_db5121af69c0
#print axioms MDLab.Ext3.e_8922b3eae6b1
#print axioms MDLab.Ext3.e_8d78665d9f74
#print axioms MDLab.Ext3.e_3a6a885dfb21
#print axioms MDLab.Ext3.e_9b2ee1ff011a
#print axioms MDLab.Ext3.e_324f9b5b6b04
#print axioms MDLab.Ext3.e_d4cb9f066fe8
#print axioms MDLab.Ext3.e_fba9066fab6b
#print axioms MDLab.Ext3.e_dc16f93844cd
#print axioms MDLab.Ext3.e_3edd8d4dd97b
#print axioms MDLab.Ext3.e_baf9ecf39b05
#print axioms MDLab.Ext3.e_8afd7577d510
#print axioms MDLab.Ext3.e_3ea9ec22c411
#print axioms MDLab.Ext3.e_cce47ed779ee
#print axioms MDLab.Ext3.e_acd7759e94aa
#print axioms MDLab.Ext3.e_a66e9d3f713f
#print axioms MDLab.Ext3.e_e1ea66acd3b5
#print axioms MDLab.Ext3.e_307bb29fc7b2
#print axioms MDLab.Ext3.e_ae200191e20d
#print axioms MDLab.Ext3.e_a3c204ca93bc
#print axioms MDLab.Ext3.e_2ad409b76c40
#print axioms MDLab.Ext3.e_cf785c9981a5
#print axioms MDLab.Ext3.e_ced3cc95bd2d
#print axioms MDLab.Ext3.e_dcc7a60c6e30
#print axioms MDLab.Ext3.e_2047fe1ebe53
#print axioms MDLab.Ext3.e_c735ed1992a6
#print axioms MDLab.Ext3.e_45401c77c3c6
#print axioms MDLab.Ext3.e_0f605e38c222
#print axioms MDLab.Ext3.e_faa5277c5679
#print axioms MDLab.Ext3.e_bf068e10c381
#print axioms MDLab.Ext3.e_100b7c7a2671
#print axioms MDLab.Ext3.e_ca96e011231f

end MDLab.Ext3

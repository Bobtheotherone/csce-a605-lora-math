import Mathlib

namespace MDLab.Ext3

set_option maxHeartbeats 400000 in
theorem e_47ee3749d7aa {R : Type*} [CommRing R] (a b : R) (x y : R) (h : (a * x + b * (a * (a * x + b * x) + b * y)) = (a * y + b * (a * (a * x + b * x) + b * y))) : (a * x + b * x) = (a * y + b * x) := by
  first
    | ring1
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h
    | linear_combination a * a * h
    | linear_combination b * b * h
    | linear_combination a * b * h

set_option maxHeartbeats 400000 in
theorem e_e8f530578be6 {R : Type*} [CommRing R] (a b : R) (x y z : R) (h : (a * x + b * (a * x + b * y)) = (a * y + b * (a * x + b * y))) : (a * x + b * z) = (a * y + b * z) := by
  first
    | ring1
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h
    | linear_combination a * a * h
    | linear_combination b * b * h
    | linear_combination a * b * h

set_option maxHeartbeats 400000 in
theorem e_4fedf5322128 {R : Type*} [CommRing R] (a b : R) (x y : R) (h : (a * x + b * x) = (a * x + b * y)) : (a * y + b * x) = (a * y + b * y) := by
  first
    | ring1
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h
    | linear_combination a * a * h
    | linear_combination b * b * h
    | linear_combination a * b * h

set_option maxHeartbeats 400000 in
theorem e_a0a359194223 {R : Type*} [CommRing R] (a b : R) (x y z : R) (h : (a * x + b * x) = (a * x + b * y)) : (a * z + b * x) = (a * z + b * y) := by
  first
    | ring1
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h
    | linear_combination a * a * h
    | linear_combination b * b * h
    | linear_combination a * b * h

set_option maxHeartbeats 400000 in
theorem e_5188100346eb {R : Type*} [CommRing R] (a b : R) (x y : R) (h : (a * x + b * x) = (a * y + b * x)) : (a * x + b * y) = (a * y + b * y) := by
  first
    | ring1
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h
    | linear_combination a * a * h
    | linear_combination b * b * h
    | linear_combination a * b * h

set_option maxHeartbeats 400000 in
theorem e_b4c4a886cebf {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x : M) (h : ((x * x) * x) = x) : x = (x * (x * x)) := by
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
theorem e_5fddc92e6039 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * x) = (x * x)) : ((x * y) * x) = y := by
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
theorem e_bacfcbda3ff5 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : ((x * x) * y) = (x * y)) : ((x * z) * x) = z := by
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
theorem e_6ca676153c01 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * y) = (x * y)) : (x * (y * y)) = (y * (y * x)) := by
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
theorem e_87116167327c {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = x) : x = (x * (x * y)) := by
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
theorem e_e006059cb1d4 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * x)) : x = (y * x) := by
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
theorem e_ef4abfe24128 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * y)) : ((x * x) * (x * y)) = (y * x) := by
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
theorem e_77be29f203f4 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * y) = (x * y)) : x = (y * (y * x)) := by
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
theorem e_0a88697464f2 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * y) = (y * y)) : (x * (y * (x * x))) = (x * y) := by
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
theorem e_956036713d49 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : ((x * y) * z) = (x * y)) : y = (z * y) := by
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
theorem e_46ad694c9321 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x : M) (h : x = (x * (x * x))) : ((x * x) * x) = x := by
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
theorem e_9b8b43d78e01 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * (x * y))) : y = (y * (x * y)) := by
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
theorem e_9e43f63b8930 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * (y * (y * x)))) : ((y * (y * x)) * x) = x := by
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
theorem e_07a91c2be1b1 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * (y * y))) : ((y * y) * x) = x := by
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
theorem e_199509e3e262 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * (y * z))) : ((y * z) * x) = x := by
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
theorem e_5bbbf780568c {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * x)) : ((x * x) * y) = y := by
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
theorem e_40fcc63fbce4 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * x)) : y = (y * (x * x)) := by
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
theorem e_5a286e1063ba {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * x) * y) = (x * (x * y)) := by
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
theorem e_766f7ba35b26 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * y) * x) = (x * (y * x)) := by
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
theorem e_b5c61717c90a {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * y)) : ((x * y) * z) = (x * (y * z)) := by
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
theorem e_67845775e980 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * y)) : ((x * z) * y) = (x * z) := by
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
theorem e_2678019a9d3c {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((y * y) * x) = x := by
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
theorem e_5adc8571c877 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * y)) : ((y * y) * z) = z := by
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
theorem e_d7518f7f7c45 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (x * (y * y)) := by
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
theorem e_4736e9a1c253 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * ((x * y) * y)) := by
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
theorem e_23ddc5ec9e89 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * ((y * x) * y)) := by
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
theorem e_a5357545605e {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * ((y * y) * x)) := by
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
theorem e_99b378b5c1ba {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * (y * x)) := by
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
theorem e_41b185696f14 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : (x * (y * y)) = (x * y) := by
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
theorem e_85fe9a4b4462 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : (x * y) = (y * x) := by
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
theorem e_155bab33c56f {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * y)) : (z * (z * y)) = (z * z) := by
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
theorem e_4840eaec92ca {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * x) * y) = (y * (x * x)) := by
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
theorem e_805d61fcd103 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * (x * y)) = (y * (x * x)) := by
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
theorem e_0ac77a42555a {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = (x * (y * y)) := by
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
theorem e_0928f7c46599 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (y * x)) : ((x * y) * z) = (x * z) := by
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
theorem e_78243285a61b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * x) * (y * y)) = x := by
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
theorem e_6b4d7ef7249d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * x) * y) = x := by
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
theorem e_a8e31f61190e {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * y) * x) = (y * x) := by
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
theorem e_0c522aed950d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (x * (y * (y * y))) := by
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
theorem e_380bde183148 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (y * (x * (y * y))) := by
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
theorem e_d730cff98f83 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * (x * y)) = (x * x) := by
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
theorem e_a3aa4554862d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * (y * x)) = (y * (x * x)) := by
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
theorem e_7ff21accf58b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * y) = (y * x) := by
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
theorem e_e398de6b2abc {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (x * y)) = (x * x)) : ((y * x) * x) = (x * (y * x)) := by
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
theorem e_a3fe06918322 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (x * y)) = (x * y)) : ((x * x) * x) = (x * (x * x)) := by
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
theorem e_0fb97eac5b10 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (x * y)) = (x * y)) : (x * (y * x)) = (x * y) := by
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
theorem e_c73a05ca023d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * x)) = (x * y)) : ((x * y) * x) = (x * y) := by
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
theorem e_1f19b8b896bb {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : ((x * y) * y) = (x * y) := by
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
theorem e_48c42c8e70b1 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : (x * y) = (y * (x * y)) := by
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
theorem e_906b1431e1b0 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (y * y)) : y = (y * x) := by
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
theorem e_773c54f4fc20 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : (x * (y * z)) = (x * y)) : z = (z * z) := by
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

#print axioms MDLab.Ext3.e_47ee3749d7aa
#print axioms MDLab.Ext3.e_e8f530578be6
#print axioms MDLab.Ext3.e_4fedf5322128
#print axioms MDLab.Ext3.e_a0a359194223
#print axioms MDLab.Ext3.e_5188100346eb
#print axioms MDLab.Ext3.e_b4c4a886cebf
#print axioms MDLab.Ext3.e_5fddc92e6039
#print axioms MDLab.Ext3.e_bacfcbda3ff5
#print axioms MDLab.Ext3.e_6ca676153c01
#print axioms MDLab.Ext3.e_87116167327c
#print axioms MDLab.Ext3.e_e006059cb1d4
#print axioms MDLab.Ext3.e_ef4abfe24128
#print axioms MDLab.Ext3.e_401709bd560c
#print axioms MDLab.Ext3.e_77be29f203f4
#print axioms MDLab.Ext3.e_0a88697464f2
#print axioms MDLab.Ext3.e_956036713d49
#print axioms MDLab.Ext3.e_46ad694c9321
#print axioms MDLab.Ext3.e_21bc4e6fc3d1
#print axioms MDLab.Ext3.e_9b8b43d78e01
#print axioms MDLab.Ext3.e_9e43f63b8930
#print axioms MDLab.Ext3.e_07a91c2be1b1
#print axioms MDLab.Ext3.e_199509e3e262
#print axioms MDLab.Ext3.e_5bbbf780568c
#print axioms MDLab.Ext3.e_40fcc63fbce4
#print axioms MDLab.Ext3.e_5a286e1063ba
#print axioms MDLab.Ext3.e_766f7ba35b26
#print axioms MDLab.Ext3.e_765f7ae6109e
#print axioms MDLab.Ext3.e_f4d56b9a2721
#print axioms MDLab.Ext3.e_b5c61717c90a
#print axioms MDLab.Ext3.e_67845775e980
#print axioms MDLab.Ext3.e_52bcd44756bb
#print axioms MDLab.Ext3.e_e89d6563ca98
#print axioms MDLab.Ext3.e_ddc661c7df6b
#print axioms MDLab.Ext3.e_2678019a9d3c
#print axioms MDLab.Ext3.e_5adc8571c877
#print axioms MDLab.Ext3.e_d7518f7f7c45
#print axioms MDLab.Ext3.e_4736e9a1c253
#print axioms MDLab.Ext3.e_23ddc5ec9e89
#print axioms MDLab.Ext3.e_a5357545605e
#print axioms MDLab.Ext3.e_3c9332f4c982
#print axioms MDLab.Ext3.e_db5121af69c0
#print axioms MDLab.Ext3.e_99b378b5c1ba
#print axioms MDLab.Ext3.e_41b185696f14
#print axioms MDLab.Ext3.e_85fe9a4b4462
#print axioms MDLab.Ext3.e_155bab33c56f
#print axioms MDLab.Ext3.e_4840eaec92ca
#print axioms MDLab.Ext3.e_805d61fcd103
#print axioms MDLab.Ext3.e_3a6a885dfb21
#print axioms MDLab.Ext3.e_0ac77a42555a
#print axioms MDLab.Ext3.e_9b2ee1ff011a
#print axioms MDLab.Ext3.e_324f9b5b6b04
#print axioms MDLab.Ext3.e_0928f7c46599
#print axioms MDLab.Ext3.e_78243285a61b
#print axioms MDLab.Ext3.e_6b4d7ef7249d
#print axioms MDLab.Ext3.e_3edd8d4dd97b
#print axioms MDLab.Ext3.e_a8e31f61190e
#print axioms MDLab.Ext3.e_0c522aed950d
#print axioms MDLab.Ext3.e_cce47ed779ee
#print axioms MDLab.Ext3.e_380bde183148
#print axioms MDLab.Ext3.e_307bb29fc7b2
#print axioms MDLab.Ext3.e_d730cff98f83
#print axioms MDLab.Ext3.e_a3aa4554862d
#print axioms MDLab.Ext3.e_7ff21accf58b
#print axioms MDLab.Ext3.e_e398de6b2abc
#print axioms MDLab.Ext3.e_a3fe06918322
#print axioms MDLab.Ext3.e_0fb97eac5b10
#print axioms MDLab.Ext3.e_c73a05ca023d
#print axioms MDLab.Ext3.e_1f19b8b896bb
#print axioms MDLab.Ext3.e_0f605e38c222
#print axioms MDLab.Ext3.e_faa5277c5679
#print axioms MDLab.Ext3.e_48c42c8e70b1
#print axioms MDLab.Ext3.e_906b1431e1b0
#print axioms MDLab.Ext3.e_773c54f4fc20

end MDLab.Ext3

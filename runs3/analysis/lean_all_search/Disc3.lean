import Mathlib

namespace MDLab.Disc3

set_option maxHeartbeats 400000 in
theorem s_47ee3749d7aa {R : Type*} [CommRing R] (a b : R) (x y : R) (h : (a * x + b * (a * (a * x + b * x) + b * y)) = (a * y + b * (a * (a * x + b * x) + b * y))) : (a * x + b * x) = (a * y + b * x) := by
  first
    | ring
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h

set_option maxHeartbeats 400000 in
theorem s_e8f530578be6 {R : Type*} [CommRing R] (a b : R) (x y z : R) (h : (a * x + b * (a * x + b * y)) = (a * y + b * (a * x + b * y))) : (a * x + b * z) = (a * y + b * z) := by
  first
    | ring
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h

set_option maxHeartbeats 400000 in
theorem s_4fedf5322128 {R : Type*} [CommRing R] (a b : R) (x y : R) (h : (a * x + b * x) = (a * x + b * y)) : (a * y + b * x) = (a * y + b * y) := by
  first
    | ring
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h

set_option maxHeartbeats 400000 in
theorem s_a0a359194223 {R : Type*} [CommRing R] (a b : R) (x y z : R) (h : (a * x + b * x) = (a * x + b * y)) : (a * z + b * x) = (a * z + b * y) := by
  first
    | ring
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h

set_option maxHeartbeats 400000 in
theorem s_5188100346eb {R : Type*} [CommRing R] (a b : R) (x y : R) (h : (a * x + b * x) = (a * y + b * x)) : (a * x + b * y) = (a * y + b * y) := by
  first
    | ring
    | linear_combination h
    | linear_combination a * h
    | linear_combination b * h
    | linear_combination (-1 : R) * h
    | linear_combination (a + b) * h
    | linear_combination (a - b) * h

set_option maxHeartbeats 400000 in
theorem s_b4c4a886cebf {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x : M) (h : ((x * x) * x) = x) : x = (x * (x * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_5fddc92e6039 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * x) = (x * x)) : ((x * y) * x) = y := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_bacfcbda3ff5 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : ((x * x) * y) = (x * y)) : ((x * z) * x) = z := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_6ca676153c01 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * x) * y) = (x * y)) : (x * (y * y)) = (y * (y * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_87116167327c {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = x) : x = (x * (x * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_e006059cb1d4 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * x)) : x = (y * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_ef4abfe24128 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * x) = (x * y)) : ((x * x) * (x * y)) = (y * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_401709bd560c {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * y) = (x * y)) : x = (y * (x * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_77be29f203f4 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * y) = (x * y)) : x = (y * (y * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_0a88697464f2 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : ((x * y) * y) = (y * y)) : (x * (y * (x * x))) = (x * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_956036713d49 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : ((x * y) * z) = (x * y)) : y = (z * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_46ad694c9321 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x : M) (h : x = (x * (x * x))) : ((x * x) * x) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_21bc4e6fc3d1 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * (x * y))) : ((x * y) * x) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_9b8b43d78e01 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * (x * y))) : y = (y * (x * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_9e43f63b8930 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * (y * (y * x)))) : ((y * (y * x)) * x) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_07a91c2be1b1 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * (y * y))) : ((y * y) * x) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_199509e3e262 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * (y * z))) : ((y * z) * x) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_5bbbf780568c {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * x)) : ((x * x) * y) = y := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_40fcc63fbce4 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * x)) : y = (y * (x * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_5a286e1063ba {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * x) * y) = (x * (x * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_766f7ba35b26 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * y) * x) = (x * (y * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_765f7ae6109e {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * y) * y) = (x * (y * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_f4d56b9a2721 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((x * y) * y) = (y * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_b5c61717c90a {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * y)) : ((x * y) * z) = (x * (y * z)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_67845775e980 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * y)) : ((x * z) * y) = (x * z) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_52bcd44756bb {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((y * x) * y) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_e89d6563ca98 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((y * x) * y) = (x * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_ddc661c7df6b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((y * x) * y) = (y * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_2678019a9d3c {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : ((y * y) * x) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_5adc8571c877 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * y)) : ((y * y) * z) = z := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_d7518f7f7c45 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (x * (y * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_4736e9a1c253 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * ((x * y) * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_23ddc5ec9e89 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * ((y * x) * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_a5357545605e {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * ((y * y) * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_3c9332f4c982 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * (x * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_db5121af69c0 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * (y * (x * y))) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_99b378b5c1ba {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : x = (y * (y * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_41b185696f14 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : (x * (y * y)) = (x * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_85fe9a4b4462 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (x * y)) : (x * y) = (y * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_155bab33c56f {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (x * y)) : (z * (z * y)) = (z * z) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_4840eaec92ca {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * x) * y) = (y * (x * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_805d61fcd103 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * (x * y)) = (y * (x * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_3a6a885dfb21 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_0ac77a42555a {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = (x * (y * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_9b2ee1ff011a {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = (x * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_324f9b5b6b04 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((x * y) * y) = (y * (y * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_0928f7c46599 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : x = (y * x)) : ((x * y) * z) = (x * z) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_78243285a61b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * x) * (y * y)) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_6b4d7ef7249d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * x) * y) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_3edd8d4dd97b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * y) * x) = x := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_a8e31f61190e {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : ((y * y) * x) = (y * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_0c522aed950d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (x * (y * (y * y))) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_cce47ed779ee {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (x * (y * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_380bde183148 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (y * (x * (y * y))) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_307bb29fc7b2 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : x = (y * (x * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_d730cff98f83 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * (x * y)) = (x * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_a3aa4554862d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * (y * x)) = (y * (x * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_7ff21accf58b {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : x = (y * x)) : (x * y) = (y * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_e398de6b2abc {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (x * y)) = (x * x)) : ((y * x) * x) = (x * (y * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_a3fe06918322 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (x * y)) = (x * y)) : ((x * x) * x) = (x * (x * x)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_0fb97eac5b10 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (x * y)) = (x * y)) : (x * (y * x)) = (x * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_c73a05ca023d {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * x)) = (x * y)) : ((x * y) * x) = (x * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_1f19b8b896bb {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : ((x * y) * y) = (x * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_0f605e38c222 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : x = (x * (y * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_faa5277c5679 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : x = (x * y) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_48c42c8e70b1 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (x * y)) : (x * y) = (y * (x * y)) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_906b1431e1b0 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y : M) (h : (x * (y * y)) = (y * y)) : y = (y * x) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

set_option maxHeartbeats 400000 in
theorem s_773c54f4fc20 {M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b) (x y z : M) (h : (x * (y * z)) = (x * y)) : z = (z * z) := by
  first
    | rfl
    | simp only [mul_assoc]
    | (simp only [mul_assoc] at *; assumption)
    | simp [mul_assoc, mul_comm, mul_left_comm] at *
    | grind
    | aesop

#print axioms MDLab.Disc3.s_47ee3749d7aa
#print axioms MDLab.Disc3.s_e8f530578be6
#print axioms MDLab.Disc3.s_4fedf5322128
#print axioms MDLab.Disc3.s_a0a359194223
#print axioms MDLab.Disc3.s_5188100346eb
#print axioms MDLab.Disc3.s_b4c4a886cebf
#print axioms MDLab.Disc3.s_5fddc92e6039
#print axioms MDLab.Disc3.s_bacfcbda3ff5
#print axioms MDLab.Disc3.s_6ca676153c01
#print axioms MDLab.Disc3.s_87116167327c
#print axioms MDLab.Disc3.s_e006059cb1d4
#print axioms MDLab.Disc3.s_ef4abfe24128
#print axioms MDLab.Disc3.s_401709bd560c
#print axioms MDLab.Disc3.s_77be29f203f4
#print axioms MDLab.Disc3.s_0a88697464f2
#print axioms MDLab.Disc3.s_956036713d49
#print axioms MDLab.Disc3.s_46ad694c9321
#print axioms MDLab.Disc3.s_21bc4e6fc3d1
#print axioms MDLab.Disc3.s_9b8b43d78e01
#print axioms MDLab.Disc3.s_9e43f63b8930
#print axioms MDLab.Disc3.s_07a91c2be1b1
#print axioms MDLab.Disc3.s_199509e3e262
#print axioms MDLab.Disc3.s_5bbbf780568c
#print axioms MDLab.Disc3.s_40fcc63fbce4
#print axioms MDLab.Disc3.s_5a286e1063ba
#print axioms MDLab.Disc3.s_766f7ba35b26
#print axioms MDLab.Disc3.s_765f7ae6109e
#print axioms MDLab.Disc3.s_f4d56b9a2721
#print axioms MDLab.Disc3.s_b5c61717c90a
#print axioms MDLab.Disc3.s_67845775e980
#print axioms MDLab.Disc3.s_52bcd44756bb
#print axioms MDLab.Disc3.s_e89d6563ca98
#print axioms MDLab.Disc3.s_ddc661c7df6b
#print axioms MDLab.Disc3.s_2678019a9d3c
#print axioms MDLab.Disc3.s_5adc8571c877
#print axioms MDLab.Disc3.s_d7518f7f7c45
#print axioms MDLab.Disc3.s_4736e9a1c253
#print axioms MDLab.Disc3.s_23ddc5ec9e89
#print axioms MDLab.Disc3.s_a5357545605e
#print axioms MDLab.Disc3.s_3c9332f4c982
#print axioms MDLab.Disc3.s_db5121af69c0
#print axioms MDLab.Disc3.s_99b378b5c1ba
#print axioms MDLab.Disc3.s_41b185696f14
#print axioms MDLab.Disc3.s_85fe9a4b4462
#print axioms MDLab.Disc3.s_155bab33c56f
#print axioms MDLab.Disc3.s_4840eaec92ca
#print axioms MDLab.Disc3.s_805d61fcd103
#print axioms MDLab.Disc3.s_3a6a885dfb21
#print axioms MDLab.Disc3.s_0ac77a42555a
#print axioms MDLab.Disc3.s_9b2ee1ff011a
#print axioms MDLab.Disc3.s_324f9b5b6b04
#print axioms MDLab.Disc3.s_0928f7c46599
#print axioms MDLab.Disc3.s_78243285a61b
#print axioms MDLab.Disc3.s_6b4d7ef7249d
#print axioms MDLab.Disc3.s_3edd8d4dd97b
#print axioms MDLab.Disc3.s_a8e31f61190e
#print axioms MDLab.Disc3.s_0c522aed950d
#print axioms MDLab.Disc3.s_cce47ed779ee
#print axioms MDLab.Disc3.s_380bde183148
#print axioms MDLab.Disc3.s_307bb29fc7b2
#print axioms MDLab.Disc3.s_d730cff98f83
#print axioms MDLab.Disc3.s_a3aa4554862d
#print axioms MDLab.Disc3.s_7ff21accf58b
#print axioms MDLab.Disc3.s_e398de6b2abc
#print axioms MDLab.Disc3.s_a3fe06918322
#print axioms MDLab.Disc3.s_0fb97eac5b10
#print axioms MDLab.Disc3.s_c73a05ca023d
#print axioms MDLab.Disc3.s_1f19b8b896bb
#print axioms MDLab.Disc3.s_0f605e38c222
#print axioms MDLab.Disc3.s_faa5277c5679
#print axioms MDLab.Disc3.s_48c42c8e70b1
#print axioms MDLab.Disc3.s_906b1431e1b0
#print axioms MDLab.Disc3.s_773c54f4fc20

end MDLab.Disc3

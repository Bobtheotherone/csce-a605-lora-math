/-!
# E5833 in the trace-tree magma (core Lean 4, no Mathlib, no sorry, no native_decide)

Law E5833:  x = y ◇ (x ◇ (y ◇ ((z ◇ x) ◇ y)))   for all x y z.

Carrier: finite binary trees over atoms (`Nat`) with free pairing `node`.
`S`, `C` : the least fixed point of the spec, as mutual inductive predicates
  S a b o  :<->  o = node a b  ∨  C a b o
  C a b o  :<->  ∃ x y z w u, a = y ∧ b = node x (node y u) ∧ o = x ∧ S z x w ∧ S w y u
`ex b`    : decision procedure for "b is an exceptional right argument", by structural
            (well-founded) recursion; `ex_iff` proves it decides the least fixed point.
`op a b`  : the operation:  b.left if C a b (b.left) holds, else node a b.
-/

inductive Tree : Type where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq, Repr

namespace Tree

def size : Tree → Nat
  | atom _ => 1
  | node l r => l.size + r.size + 1

def left : Tree → Tree
  | node l _ => l
  | t => t

def right : Tree → Tree
  | node _ r => r
  | t => t

mutual
/-- `S a b o`: `o` is a value of `a ◇ b` (the free product, or an exceptional output). -/
inductive S : Tree → Tree → Tree → Prop where
  | free (a b : Tree) : S a b (node a b)
  | exc {a b o : Tree} : C a b o → S a b o
/-- `C a b o`: `a ◇ b` is exceptional with output `o`. -/
inductive C : Tree → Tree → Tree → Prop where
  | mk {x y z w u : Tree} : S z x w → S w y u → C y (node x (node y u)) x
end

theorem S_iff {a b o : Tree} : S a b o ↔ o = node a b ∨ C a b o := by
  constructor
  · intro h
    cases h with
    | free => exact Or.inl rfl
    | exc h => exact Or.inr h
  · rintro (h | h)
    · subst h; exact S.free a b
    · exact S.exc h

theorem C_iff {a b o : Tree} :
    C a b o ↔ ∃ u, b = node o (node a u) ∧ ∃ z w, S z o w ∧ S w a u := by
  constructor
  · intro h
    cases h with
    | mk h1 h2 => exact ⟨_, rfl, _, _, h1, h2⟩
  · rintro ⟨u, rfl, z, w, h1, h2⟩
    exact C.mk h1 h2

theorem C_shape {a b o : Tree} (h : C a b o) : ∃ u, b = node o (node a u) := by
  obtain ⟨u, hu, -⟩ := C_iff.mp h
  exact ⟨u, hu⟩

/-- (1) Well-definedness: `C` is functional; the output is the left component of `b`. -/
theorem C_functional {a b o o' : Tree} (h : C a b o) (h' : C a b o') : o = o' := by
  obtain ⟨u, rfl⟩ := C_shape h
  obtain ⟨u', hu'⟩ := C_shape h'
  injection hu'

/-- `rightIs o w = true ↔ ∃ z, w = node z o` -/
def rightIs (o : Tree) : Tree → Bool
  | node _ r => decide (r = o)
  | atom _ => false

theorem rightIs_iff {o w : Tree} : rightIs o w = true ↔ ∃ z, w = node z o := by
  cases w with
  | atom n => simp [rightIs]
  | node l r =>
    simp only [rightIs, decide_eq_true_eq, node.injEq]
    constructor
    · intro h; exact ⟨l, rfl, h⟩
    · rintro ⟨z, _, h⟩; exact h

/-- decides `∃ z, S z o w`, given `e = ex o` -/
def vB (o w : Tree) (e : Bool) : Bool := rightIs o w || (decide (o.left = w) && e)

/-- (2) Decision procedure, by structural recursion (recursive calls on the proper
subtrees `o` and `a` of `node o (node a u)`):
`ex b = true ↔ ∃ a o, C a b o` (see `ex_iff`); then necessarily `a = b.right.left`,
`o = b.left`.  Witnesses are forced:
  S w a u  ⇒  u = node w a  (w = u.left)   or  a = node u (node w _)  (w = a.right.left)
  S z o w  ⇒  w = node z o                 or  o = node w (node z _). -/
def ex : Tree → Bool
  | node o (node a u) =>
      (rightIs a u && vB o u.left (ex o)) ||
      (decide (a.left = u) && ex a && vB o a.right.left (ex o))
  | _ => false

theorem vB_iff {o w : Tree} (iho : ex o = true ↔ ∃ a o', C a o o') :
    vB o w (ex o) = true ↔ ∃ z, S z o w := by
  simp only [vB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hw, he⟩)
    · obtain ⟨z, rfl⟩ := rightIs_iff.mp h
      exact ⟨z, S.free z o⟩
    · obtain ⟨a, o', hC⟩ := iho.mp he
      obtain ⟨u, rfl⟩ := C_shape hC
      simp only [left] at hw
      subst hw
      exact ⟨a, S.exc hC⟩
  · rintro ⟨z, hS⟩
    rcases S_iff.mp hS with h | h
    · exact Or.inl (rightIs_iff.mpr ⟨z, h⟩)
    · obtain ⟨u, hu⟩ := C_shape h
      refine Or.inr ⟨?_, iho.mpr ⟨z, w, h⟩⟩
      subst hu
      rfl

/-- (2) `ex` decides the least fixed point `C`. -/
theorem ex_iff : ∀ b : Tree, ex b = true ↔ ∃ a o, C a b o
  | atom n => by
      constructor
      · intro h; simp [ex] at h
      · rintro ⟨a, o, h⟩
        obtain ⟨u, hu⟩ := C_shape h
        cases hu
  | node o (atom n) => by
      constructor
      · intro h; simp [ex] at h
      · rintro ⟨a, o', h⟩
        obtain ⟨u, hu⟩ := C_shape h
        injection hu with _ h2
        cases h2
  | node o (node a u) => by
      have iho := ex_iff o
      have iha := ex_iff a
      have hex : ex (node o (node a u)) =
          ((rightIs a u && vB o u.left (ex o)) ||
           (decide (a.left = u) && ex a && vB o a.right.left (ex o))) := by
        simp only [ex]
      rw [hex]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · obtain ⟨w, rfl⟩ := rightIs_iff.mp h1
          obtain ⟨z, hz⟩ := (vB_iff iho).mp h2
          exact ⟨a, o, C.mk hz (S.free w a)⟩
        · obtain ⟨a', o', hC⟩ := iha.mp h2
          obtain ⟨v, rfl⟩ := C_shape hC
          simp only [left] at h1
          subst h1
          obtain ⟨z, hz⟩ := (vB_iff iho).mp h3
          simp only [left, right] at hz
          exact ⟨_, o, C.mk hz (S.exc hC)⟩
      · rintro ⟨a', o', h⟩
        obtain ⟨u', hu', z, w, h1, h2⟩ := C_iff.mp h
        injection hu' with e1 e2
        injection e2 with e3 e4
        subst e1; subst e3; subst e4
        rcases S_iff.mp h2 with h3 | h3
        · left
          refine ⟨rightIs_iff.mpr ⟨w, h3⟩, ?_⟩
          subst h3
          exact (vB_iff iho).mpr ⟨z, h1⟩
        · right
          have hea : ex a = true := iha.mpr ⟨w, u, h3⟩
          obtain ⟨v, hv⟩ := C_shape h3
          subst hv
          refine ⟨⟨rfl, hea⟩, ?_⟩
          exact (vB_iff iho).mpr ⟨z, h1⟩

/-- `C` is decidable (via `ex`). -/
theorem C_iff_ex (a b o : Tree) : C a b o ↔ (b.right.left = a ∧ b.left = o ∧ ex b = true) := by
  constructor
  · intro h
    have he : ex b = true := (ex_iff b).mpr ⟨a, o, h⟩
    obtain ⟨u, rfl⟩ := C_shape h
    exact ⟨rfl, rfl, he⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a', o', hC⟩ := (ex_iff b).mp h3
    obtain ⟨u, rfl⟩ := C_shape hC
    simp only [left, right] at h1 h2
    subst h1; subst h2
    exact hC

instance (a b o : Tree) : Decidable (C a b o) :=
  decidable_of_iff _ (C_iff_ex a b o).symm

/-- The magma operation. -/
def op (a b : Tree) : Tree :=
  if b.right.left = a ∧ ex b = true then b.left else node a b

theorem op_of_C {a b o : Tree} (h : C a b o) : op a b = o := by
  have he : ex b = true := (ex_iff b).mpr ⟨a, o, h⟩
  obtain ⟨u, rfl⟩ := C_shape h
  simp [op, he, left, right]

theorem op_cases (a b : Tree) : op a b = node a b ∨ C a b (op a b) := by
  unfold op
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a', o', hC⟩ := (ex_iff b).mp h2
    obtain ⟨u, rfl⟩ := C_shape hC
    simp only [left, right] at h1 ⊢
    subst h1
    exact Or.inr hC
  · exact Or.inl rfl

/-- `op` is exactly the operation of the spec. -/
theorem op_spec (a b : Tree) :
    (∀ o, C a b o → op a b = o) ∧ ((¬ ∃ o, C a b o) → op a b = node a b) := by
  refine ⟨fun o h => op_of_C h, fun hn => ?_⟩
  rcases op_cases a b with h | h
  · exact h
  · exact absurd ⟨_, h⟩ hn

theorem S_op (a b : Tree) : S a b (op a b) := by
  rcases op_cases a b with h | h
  · rw [h]; exact S.free a b
  · exact S.exc h

/-- r = y ◇ q is always free. -/
theorem r_free (p y : Tree) : op y (op p y) = node y (op p y) := by
  rcases op_cases y (op p y) with h | h
  · exact h
  · exfalso
    obtain ⟨u, hu⟩ := C_shape h
    rcases op_cases p y with h2 | h2
    · rw [h2] at hu
      injection hu with _ h3
      have e := congrArg size h3
      simp only [size] at e
      omega
    · obtain ⟨v, hv⟩ := C_shape h2
      have e1 := congrArg size hv
      have e2 := congrArg size hu
      simp only [size] at e1 e2
      omega

/-- s = x ◇ (node y q) is always free. -/
theorem s_free (z x y : Tree) :
    op x (node y (op (op z x) y)) = node x (node y (op (op z x) y)) := by
  generalize hp : op z x = p
  generalize hq : op p y = q
  rcases op_cases x (node y q) with h | h
  · exact h
  · exfalso
    obtain ⟨u, hu, z2, w2, hS1, hS2⟩ := C_iff.mp h
    injection hu with hy hq'
    rw [← hy] at hS1
    subst hq'
    rcases op_cases p y with h2 | h2
    · -- q free: node p y = node x u, so p = x; impossible since p = z ◇ x
      rw [h2] at hq
      injection hq with hpx _
      have e0 := congrArg size hp
      have e1 := congrArg size hpx
      rcases op_cases z x with h3 | h3
      · have e2 := congrArg size h3
        simp only [size] at e0 e1 e2
        omega
      · obtain ⟨v, hv⟩ := C_shape h3
        have e2 := congrArg size hv
        simp only [size] at e0 e1 e2
        omega
    · -- q exceptional: y = node q (node p v)
      obtain ⟨v, hv⟩ := C_shape h2
      have ey := congrArg size hv
      have eq := congrArg size hq
      rcases S_iff.mp hS1 with h3 | h3 <;> rcases S_iff.mp hS2 with h4 | h4
      · have a1 := congrArg size h3
        have a2 := congrArg size h4
        simp only [size] at ey eq a1 a2
        omega
      · obtain ⟨v4, hv4⟩ := C_shape h4
        have a1 := congrArg size h3
        have a2 := congrArg size hv4
        simp only [size] at ey eq a1 a2
        omega
      · obtain ⟨v3, hv3⟩ := C_shape h3
        have hw : node (op p y) (node p v) = node w2 (node z2 v3) := hv.symm.trans hv3
        injection hw with hw1 _
        have a1 := congrArg size hw1
        have a2 := congrArg size h4
        simp only [size] at ey eq a1 a2
        omega
      · obtain ⟨v3, hv3⟩ := C_shape h3
        have hw : node (op p y) (node p v) = node w2 (node z2 v3) := hv.symm.trans hv3
        injection hw with hw1 _
        obtain ⟨v4, hv4⟩ := C_shape h4
        have a1 := congrArg size hw1
        have a2 := congrArg size hv4
        simp only [size] at ey eq a1 a2
        omega

/-- (3) The law holds for all trees. -/
theorem law (x y z : Tree) : op y (op x (op y (op (op z x) y))) = x := by
  rw [r_free (op z x) y, s_free z x y]
  exact op_of_C (C.mk (S_op z x) (S_op (op z x) y))

/-- E5833 in the orientation  x = y ◇ (x ◇ (y ◇ ((z ◇ x) ◇ y))). -/
theorem E5833 (x y z : Tree) : x = op y (op x (op y (op (op z x) y))) :=
  (law x y z).symm

end Tree

#print axioms Tree.E5833
#print axioms Tree.ex_iff
#print axioms Tree.op_spec
#print axioms Tree.C_functional

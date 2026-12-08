import Mathlib

/-!
# Austin certificate E28770viaDual: `x = (((y*y)*y)*x)*(y*z)`

Assembled by p8/austincert.py (austincert v1 (G1, 2026-11-20)) at 2026-11-20 12:45:34 (system clock).  Kind: full.
Class key (renaming, duality): `(((x*x)*x)*y)*(x*z) = y`.
target_id: ETP 28770 from the parts of its dual 17522 (bridge test)
model part: E17522_model_tm.lean  sha256 5c266a011e10f9926e9e23971cbbcfd306f3e094cc0cd8d4282cf0974359f73b  form magma  orientation dual  producer: p8/leanmodel9.py term model {'rules': 2, 'splits': 2, 'steps': 25, 'vars': 3}
collapse part: E17522_collapse_fc.lean  sha256 dfa65b714252343676c8993f85c9123881712a7cc7465f5549a6d8f02b6c503a  form canonical  orientation dual  producer: p8/austincert.py fc (G1)
The statements below are written by the assembler before any part; the parts are checked through the bridges at the end.
-/

namespace AustinCert.E28770viaDual

/-- The law `x = (((y*y)*y)*x)*(y*z)` as a property of a magma `(M, op)`; variables in first-occurrence order. -/
abbrev Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op (op (op (op y y) y) x) (op y z))

/-- (i) The law has a nontrivial model: a magma with two distinct elements that satisfies it. -/
abbrev ModelHalf : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

/-- (ii) Every finite magma that satisfies the law is trivial. -/
abbrev FiniteCollapseHalf : Prop :=
  ∀ (M : Type) [Finite M] (op : M → M → M), Law op → ∀ a b : M, a = b

/-- Austin: a nontrivial model exists, and every finite model is trivial. -/
abbrev Austin : Prop := ModelHalf ∧ FiniteCollapseHalf

end AustinCert.E28770viaDual

namespace AustinCert.E28770viaDual.ModelPart

/-!
# A term model for  x = (y*z)*(x*(z*(z*z)))  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace TM

inductive Tr where
  | leaf : Nat → Tr
  | node : Tr → Tr → Tr
  deriving DecidableEq

open Tr

def sz : Tr → Nat
  | leaf _ => 1
  | node a b => sz a + sz b + 1

def l : Tr → Tr
  | node a _ => a
  | t => t

def r : Tr → Tr
  | node _ b => b
  | t => t

/-- rule 1:  (node X0 X1) * (node X2 (node X1 (node X1 X1)))  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (r a)) ∧ b = (node (l b) (node (r a) (node (r a) (r a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 X1) ∧ b = (node X2 (node X1 (node X1 X1))) :=
  ⟨(l a), (r a), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 X1) (node X2 (node X1 (node X1 X1))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node X1 (node (node X0 (node X2 (node X2 X2))) (node (node X0 (node X2 (node X2 X2))) (node X0 (node X2 (node X2 X2))))))  ->  X1 -/
def c2 (a b : Tr) : Prop := b = (node (l b) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))) (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node (node X0 (node X2 (node X2 X2))) (node (node X0 (node X2 (node X2 X2))) (node X0 (node X2 (node X2 X2)))))) :=
  ⟨a, (l b), (l (r (l (r b)))), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node X1 (node (node X0 (node X2 (node X2 X2))) (node (node X0 (node X2 (node X2 X2))) (node X0 (node X2 (node X2 X2)))))) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l b) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 v2) (op v0 (op v2 (op v2 v2)))) := by
  by_cases hm1 : c1 v1 v2
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1000 p1001) = v1 := by grind
    subst e1_0
    have e1_1 : (node p1002 (node p1001 (node p1001 p1001))) = v2 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op p1002 (op v0 (op (node p1002 (node p1001 (node p1001 p1001))) (op (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001)))))))
    have hn2 : ¬ c1 (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001))) := by
      intro h
      obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn3 : ¬ c2 (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001))) := by
      intro h
      obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3]
    show v0 = (op p1002 (op v0 (op (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001)))))))
    have hn4 : ¬ c1 (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001)))) := by
      intro h
      obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c2 (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001)))) := by
      intro h
      obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn4 hn5]
    show v0 = (op p1002 (op v0 (node (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001)))))))
    have hn6 : ¬ c1 v0 (node (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001))))) := by
      intro h
      obtain ⟨p1018, p1019, p1020, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 v0 (node (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001))))) := by
      intro h
      obtain ⟨p1021, p1022, p1023, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7]
    show v0 = (op p1002 (node v0 (node (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001)))))))
    have hn8 : ¬ c1 p1002 (node v0 (node (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001)))))) := by
      intro h
      obtain ⟨p1024, p1025, p1026, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy9 : c2 p1002 (node v0 (node (node p1002 (node p1001 (node p1001 p1001))) (node (node p1002 (node p1001 (node p1001 p1001))) (node p1002 (node p1001 (node p1001 p1001)))))) := c2_intro p1002 v0 p1001
    rw [op_c2 hn8 hy9]
    show v0 = v0
    rfl
  · by_cases hm10 : c2 v1 v2
    · obtain ⟨p1030, p1031, p1032, ea10, eb10⟩ := c2_elim hm10
      have e10_0 : (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) = v2 := by grind
      subst e10_0
      have e10_1 : v1 = p1030 := by grind
      subst e10_1
      rw [op_c2 hm1 hm10]
      show v0 = (op p1031 (op v0 (op (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (op (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032))))))))))
      have hn11 : ¬ c1 (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) := by
        intro h
        obtain ⟨p1039, p1040, p1041, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) := by
        intro h
        obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12]
      show v0 = (op p1031 (op v0 (op (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032))))))))))
      have hn13 : ¬ c1 (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032))))))) := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032))))))) := by
        intro h
        obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14]
      show v0 = (op p1031 (op v0 (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032))))))))))
      have hn15 : ¬ c1 v0 (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))))) := by
        intro h
        obtain ⟨p1051, p1052, p1053, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 v0 (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))))) := by
        intro h
        obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16]
      show v0 = (op p1031 (node v0 (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032))))))))))
      have hn17 : ¬ c1 p1031 (node v0 (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032))))))))) := by
        intro h
        obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy18 : c2 p1031 (node v0 (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032)))))) (node p1031 (node (node v1 (node p1032 (node p1032 p1032))) (node (node v1 (node p1032 (node p1032 p1032))) (node v1 (node p1032 (node p1032 p1032))))))))) := c2_intro p1031 v0 (node v1 (node p1032 (node p1032 p1032)))
      rw [op_c2 hn17 hy18]
      show v0 = v0
      rfl
    · rw [op_free hm1 hm10]
      show v0 = (op (node v1 v2) (op v0 (op v2 (op v2 v2))))
      have hn19 : ¬ c1 v2 v2 := by
        intro h
        obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c2 v2 v2 := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn19 hn20]
      show v0 = (op (node v1 v2) (op v0 (op v2 (node v2 v2))))
      have hn21 : ¬ c1 v2 (node v2 v2) := by
        intro h
        obtain ⟨p1069, p1070, p1071, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c2 v2 (node v2 v2) := by
        intro h
        obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn21 hn22]
      show v0 = (op (node v1 v2) (op v0 (node v2 (node v2 v2))))
      have hn23 : ¬ c1 v0 (node v2 (node v2 v2)) := by
        intro h
        obtain ⟨p1075, p1076, p1077, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 v0 (node v2 (node v2 v2)) := by
        intro h
        obtain ⟨p1078, p1079, p1080, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn23 hn24]
      show v0 = (op (node v1 v2) (node v0 (node v2 (node v2 v2))))
      have hy25 : c1 (node v1 v2) (node v0 (node v2 (node v2 v2))) := c1_intro v1 v2 v0
      rw [op_c1 hy25]
      show v0 = v0
      rfl

end TM

#print axioms TM.law

end AustinCert.E28770viaDual.ModelPart

namespace AustinCert.E28770viaDual.CollapsePart

/-!
Finite-collapse part for `x = (y*z)*(x*(z*(z*z)))`, written by p8/austincert.py fc (austincert v1 (G1, 2026-11-20)) at 2026-11-20 12:42:45.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "nodes": 11594, "merges": 11583, "passes": 2, "seconds": 0.17}; 86 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op y z) (op x (op z (op z z))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 p1 s t : M), op (op p0 p1) s = op (op p0 p1) t → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := op (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e484 : b = (op (op a a) (op b (op a (op a a)))) := h b a a
  have e2420 : (op b b) = (op (op a a) (op (op b b) (op a (op a a)))) := h (op b b) a a
  have e10187 : (op (op b b) b) = (op (op b b) (op (op (op b b) b) (op b (op b b)))) := h (op (op b b) b) b b
  have e10648 : b = (op (op (op b b) b) (op b (op b b))) := hinjL (op a a) (op (op b b) (op a (op a a))) _ _ ((congrArg (fun t => op t b) e2420.symm).trans (e10187.trans (congrArg (fun t => op t (op (op (op b b) b) (op b (op b b)))) e2420)))
  have e2411 : (op b a) = (op (op (op (op b b) b) (op b (op b b))) (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b a) (op (op b b) b) (op b (op b b))
  have e11348 : a = (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t a) e484.symm).trans (e2411.trans (congrArg (fun t => op t (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e6283 : (op b (op b a)) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op b a)) (op (op b b) b) (op b (op b b))
  have e11056 : (op b a) = (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t (op b a)) e484.symm).trans (e6283.trans (congrArg (fun t => op t (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e6281 : (op b (op b a)) = (op (op (op (op b b) b) (op b (op a b))) (op (op b (op b a)) (op (op b (op a b)) (op (op b (op a b)) (op b (op a b)))))) := h (op b (op b a)) (op (op b b) b) (op b (op a b))
  have e5777 : (op b (op a b)) = (op (op (op (op b b) a) (op b (op b b))) (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op a b)) (op (op b b) a) (op b (op b b))
  have e9703 : (op (op b b) a) = (op (op b b) (op (op (op b b) a) (op b (op b b)))) := h (op (op b b) a) b b
  have e10738 : a = (op (op (op b b) a) (op b (op b b))) := hinjL (op a a) (op (op b b) (op a (op a a))) _ _ ((congrArg (fun t => op t a) e2420.symm).trans (e9703.trans (congrArg (fun t => op t (op (op (op b b) a) (op b (op b b)))) e2420)))
  have e5799 : (op b (op a b)) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op a b)) (op (op b b) b) (op b (op b b))
  have e11124 : (op a b) = (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t (op a b)) e484.symm).trans (e5799.trans (congrArg (fun t => op t (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e11125 : (op (op (op (op b b) a) (op b (op b b))) (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a (op a b)) := congr (congrArg op e10738.symm) e11124.symm
  have e11140 : (op (op (op b b) b) (op b (op a b))) = (op (op (op b b) b) (op a (op a b))) := congrArg (op (op (op b b) b)) (e5777.trans e11125)
  have e6764 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op a a))) (op (op b (op b b)) (op (op b (op a a)) (op (op b (op a a)) (op b (op a a)))))) := h (op b (op b b)) (op (op b b) b) (op b (op a a))
  have e5293 : (op b (op a a)) = (op (op (op (op b b) a) (op b (op b b))) (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op a a)) (op (op b b) a) (op b (op b b))
  have e5315 : (op b (op a a)) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op a a)) (op (op b b) b) (op b (op b b))
  have e11188 : (op a a) = (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t (op a a)) e484.symm).trans (e5315.trans (congrArg (fun t => op t (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e11189 : (op (op (op (op b b) a) (op b (op b b))) (op (op b (op a a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a (op a a)) := congr (congrArg op e10738.symm) e11188.symm
  have e11203 : (op (op (op b b) b) (op b (op a a))) = (op (op (op b b) b) (op a (op a a))) := congrArg (op (op (op b b) b)) (e5293.trans e11189)
  have e10653 : (op (op a b) (op (op (op b b) b) (op b (op b b)))) = (op (op a b) b) := congrArg (op (op a b)) e10648.symm
  have e10165 : (op (op b b) b) = (op (op a b) (op (op (op b b) b) (op b (op b b)))) := h (op (op b b) b) a b
  have e10692 : (op (op (op a b) b) (op a (op a a))) = (op (op (op b b) b) (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) (e10653.symm.trans e10165.symm)
  have e6745 : (op b (op b b)) = (op (op (op (op b b) a) (op b (op b b))) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op b b)) (op (op b b) a) (op b (op b b))
  have e6767 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op b b)) (op (op b b) b) (op b (op b b))
  have e10984 : (op b b) = (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t (op b b)) e484.symm).trans (e6767.trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e10985 : (op (op (op (op b b) a) (op b (op b b))) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a (op b b)) := congr (congrArg op e10738.symm) e10984.symm
  have e11230 : (op (op b (op a a)) (op b (op a a))) = (op (op a (op a a)) (op a (op a a))) := congr (congrArg op (e5293.trans e11189)) (e5293.trans e11189)
  have e11231 : (op (op b (op a a)) (op (op b (op a a)) (op b (op a a)))) = (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))) := congr (congrArg op (e5293.trans e11189)) e11230
  have e11236 : (op (op b (op b b)) (op (op b (op a a)) (op (op b (op a a)) (op b (op a a))))) = (op (op a (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) := congr (congrArg op (e6745.trans e10985)) e11231
  have e10997 : (op (op b (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) = (op (op a (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) := congrArg (fun t => op t (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) (e6745.trans e10985)
  have e0 : a = (op (op a a) (op a (op a (op a a)))) := h a a a
  have e1936 : (op b a) = (op (op a a) (op (op b a) (op a (op a a)))) := h (op b a) a a
  have e8734 : (op (op b a) a) = (op (op b a) (op (op (op b a) a) (op a (op a a)))) := h (op (op b a) a) b a
  have e10904 : a = (op (op (op b a) a) (op a (op a a))) := hinjL (op a a) (op (op b a) (op a (op a a))) _ _ ((congrArg (fun t => op t a) e1936.symm).trans (e8734.trans (congrArg (fun t => op t (op (op (op b a) a) (op a (op a a)))) e1936)))
  have e10908 : (op (op a a) (op (op (op b a) a) (op a (op a a)))) = (op (op a a) a) := congrArg (op (op a a)) e10904.symm
  have e8712 : (op (op b a) a) = (op (op a a) (op (op (op b a) a) (op a (op a a)))) := h (op (op b a) a) a a
  have e10941 : (op (op (op a a) a) (op a (op a a))) = (op (op (op b a) a) (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) (e10908.symm.trans e8712.symm)
  have e6606 : (op b (op b b)) = (op (op (op (op a a) a) (op a (op a a))) (op (op b (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) := h (op b (op b b)) (op (op a a) a) (op a (op a a))
  have e11055 : (op (op b (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) = (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op a (op a (op a a))) _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) ((e0.symm.trans e10904).trans e10941.symm)).trans ((e6606.symm.trans e6745).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10738.symm.trans e0))))
  have e2873 : (op b b) = (op (op (op (op b b) a) (op b (op b b))) (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b b) (op (op b b) a) (op b (op b b))
  have e2895 : (op b b) = (op (op (op (op b b) b) (op b (op b b))) (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b b) (op (op b b) b) (op b (op b b))
  have e11248 : b = (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op b (op a (op a a))) _ _ ((congrArg (fun t => op t b) e484.symm).trans (e2895.trans (congrArg (fun t => op t (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10648.symm.trans e484))))
  have e11249 : (op (op (op (op b b) a) (op b (op b b))) (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a b) := congr (congrArg op e10738.symm) e11248.symm
  have e5638 : (op b (op a b)) = (op (op (op (op a a) a) (op a (op a a))) (op (op b (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) := h (op b (op a b)) (op (op a a) a) (op a (op a a))
  have e11187 : (op (op b (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) = (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) := hinjL (op a a) (op a (op a (op a a))) _ _ ((congrArg (fun t => op t (op (op b (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) ((e0.symm.trans e10904).trans e10941.symm)).trans ((e5638.symm.trans e5777).trans (congrArg (fun t => op t (op (op b (op a b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) (e10738.symm.trans e0))))
  have e11135 : (op (op b (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) = (op (op a (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) := congrArg (fun t => op t (op (op a (op a a)) (op (op a (op a a)) (op a (op a a))))) (e5777.trans e11125)
  have e11250 : (op (op (op (op b b) b) (op b (op a a))) (op (op b (op b b)) (op (op b (op a a)) (op (op b (op a a)) (op b (op a a)))))) = (op (op (op (op a b) b) (op a (op a a))) (op (op a (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) := congr (congrArg op (e11203.trans e10692.symm)) ((((((((e11236.trans e10997.symm).trans e11055).trans e10984.symm).trans e2873).trans e11249).trans e11124).trans e11187.symm).trans e11135)
  have e3768 : (op a (op a b)) = (op (op (op (op a b) b) (op a (op a a))) (op (op a (op a b)) (op (op a (op a a)) (op (op a (op a a)) (op a (op a a)))))) := h (op a (op a b)) (op (op a b) b) (op a (op a a))
  have e11261 : (op (op (op b b) b) (op b (op b b))) = (op (op (op b b) b) (op a (op a b))) := congrArg (op (op (op b b) b)) ((e6764.trans e11250).trans e3768.symm)
  have e6261 : (op b (op b a)) = (op (op (op (op b b) a) (op b (op b b))) (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b (op b a)) (op (op b b) a) (op b (op b b))
  have e11057 : (op (op (op (op b b) a) (op b (op b b))) (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a (op b a)) := congr (congrArg op e10738.symm) e11056.symm
  have e11169 : (op (op b (op a b)) (op b (op a b))) = (op (op a (op a b)) (op a (op a b))) := congr (congrArg op (e5777.trans e11125)) (e5777.trans e11125)
  have e11170 : (op (op b (op a b)) (op (op b (op a b)) (op b (op a b)))) = (op (op a (op a b)) (op (op a (op a b)) (op a (op a b)))) := congr (congrArg op (e5777.trans e11125)) e11169
  have e11176 : (op (op b (op b a)) (op (op b (op a b)) (op (op b (op a b)) (op b (op a b))))) = (op (op a (op b a)) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op (e6261.trans e11057)) e11170
  have e11035 : (op (op b (op b b)) (op b (op b b))) = (op (op a (op b b)) (op a (op b b))) := congr (congrArg op (e6745.trans e10985)) (e6745.trans e10985)
  have e11013 : (op (op b (op b b)) (op a (op b b))) = (op (op a (op b b)) (op a (op b b))) := congrArg (fun t => op t (op a (op b b))) (e6745.trans e10985)
  have e11272 : (op (op b (op b b)) (op a (op b b))) = (op (op a (op a b)) (op a (op a b))) := congr (congrArg op ((e6764.trans e11250).trans e3768.symm)) ((((e10985.symm.trans e6745.symm).trans e6764).trans e11250).trans e3768.symm)
  have e11273 : (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))) = (op (op a (op a b)) (op (op a (op a b)) (op a (op a b)))) := congr (congrArg op ((e6764.trans e11250).trans e3768.symm)) ((e11035.trans e11013.symm).trans e11272)
  have e11279 : (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a (op b a)) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op (e6261.trans e11057)) e11273
  have e2389 : (op b a) = (op (op (op (op b b) a) (op b (op b b))) (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) := h (op b a) (op (op b b) a) (op b (op b b))
  have e11349 : (op (op (op (op b b) a) (op b (op b b))) (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b)))))) = (op a a) := congr (congrArg op e10738.symm) e11348.symm
  have e11350 : (op (op (op (op b b) b) (op b (op a b))) (op (op b (op b a)) (op (op b (op a b)) (op (op b (op a b)) (op b (op a b)))))) = (op b (op a a)) := congr (congrArg op ((e11140.trans e11261.symm).trans e10648.symm)) ((((e11176.trans e11279.symm).trans e11056.symm).trans e2389).trans e11349)
  have e10649 : (op (op (op b b) b) (op (op (op b b) b) (op b (op b b)))) = (op (op (op b b) b) b) := congrArg (op (op (op b b) b)) e10648.symm
  have e10275 : (op (op b b) b) = (op (op (op b b) b) (op (op (op b b) b) (op b (op b b)))) := h (op (op b b) b) (op b b) b
  have e10739 : (op (op (op (op b b) b) b) (op (op (op b b) a) (op b (op b b)))) = (op (op (op b b) b) a) := congr (congrArg op (e10649.symm.trans e10275.symm)) e10738.symm
  have e10143 : (op (op b b) a) = (op (op (op (op b b) b) b) (op (op (op b b) a) (op b (op b b)))) := h (op (op b b) a) (op (op b b) b) b
  have e9218 : (op (op b a) b) = (op (op b a) (op (op (op b a) b) (op a (op a a)))) := h (op (op b a) b) b a
  have e10824 : b = (op (op (op b a) b) (op a (op a a))) := hinjL (op a a) (op (op b a) (op a (op a a))) _ _ ((congrArg (fun t => op t b) e1936.symm).trans (e9218.trans (congrArg (fun t => op t (op (op (op b a) b) (op a (op a a)))) e1936)))
  have e10825 : (op (op (op (op b b) b) a) (op (op (op b a) b) (op a (op a a)))) = (op (op (op b b) a) b) := congr (congrArg op (e10739.symm.trans e10143.symm)) e10824.symm
  have e9658 : (op (op b a) b) = (op (op (op (op b b) b) a) (op (op (op b a) b) (op a (op a a)))) := h (op (op b a) b) (op (op b b) b) a
  have e9196 : (op (op b a) b) = (op (op a a) (op (op (op b a) b) (op a (op a a)))) := h (op (op b a) b) a a
  have e10828 : (op (op a a) (op (op (op b a) b) (op a (op a a)))) = (op (op a a) b) := congrArg (op (op a a)) e10824.symm
  have e10863 : (op (op (op a a) b) (op a (op a a))) = (op (op (op b a) b) (op a (op a a))) := congrArg (fun t => op t (op a (op a a))) (e10828.symm.trans e9196.symm)
  have e925 : b = (op (op (op (op b b) a) b) (op b (op b (op b b)))) := h b (op (op b b) a) b
  have e11504 : (op a (op a a)) = (op b (op b (op b b))) := hinjL (op a a) b _ _ ((congrArg (fun t => op t (op a (op a a))) (Eq.refl (op (op a a) b))).trans (((e10863.trans e10824.symm).trans e925).trans (congrArg (fun t => op t (op b (op b (op b b)))) (((e10825.symm.trans e9658.symm).trans e9196).trans e10828))))
  have e8228 : (op (op a b) b) = (op (op a a) (op (op (op a b) b) (op a (op a a)))) := h (op (op a b) b) a a
  have e10685 : (op (op (op a b) b) (op b (op b b))) = (op (op (op b b) b) (op b (op b b))) := congrArg (fun t => op t (op b (op b b))) (e10653.symm.trans e10165.symm)
  have e947 : b = (op (op (op (op b b) b) b) (op b (op b (op b b)))) := h b (op (op b b) b) b
  have e11433 : (op b (op b b)) = (op b (op b (op b b))) := hinjL (op a a) (op (op (op a b) b) (op a (op a a))) _ _ ((congrArg (fun t => op t (op b (op b b))) e8228.symm).trans (((e10685.trans e10648.symm).trans e947).trans (congrArg (fun t => op t (op b (op b (op b b)))) ((((e10649.symm.trans e10275.symm).trans e10165).trans e10653).trans e8228))))
  have e11508 : (op (op b (op b a)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a (op a b)) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op ((((((((e6281.trans e11350).trans e5293).trans e11189).trans e11504).trans e11433.symm).trans e6764).trans e11250).trans e3768.symm)) e11273
  have e11278 : (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a (op a b)) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op ((e6764.trans e11250).trans e3768.symm)) e11273
  have e11536 : (op (op b a) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a b) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op (((((e11056.trans e11508).trans e11278.symm).trans e10984.symm).trans e2873).trans e11249)) e11273
  have e11281 : (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b (op b b))))) = (op (op a b) (op (op a (op a b)) (op (op a (op a b)) (op a (op a b))))) := congr (congrArg op (e2873.trans e11249)) e11273
  exact (((e11348.trans e11536).trans e11281.symm).trans e11248.symm)

end AustinCert.E28770viaDual.CollapsePart

theorem AustinCert.E28770viaDual.model_half : _root_.AustinCert.E28770viaDual.ModelHalf :=
  ⟨_root_.AustinCert.E28770viaDual.ModelPart.TM.Tr, (fun a b => _root_.AustinCert.E28770viaDual.ModelPart.TM.op b a), ⟨_root_.AustinCert.E28770viaDual.ModelPart.TM.Tr.leaf 0, _root_.AustinCert.E28770viaDual.ModelPart.TM.Tr.leaf 1, by decide⟩, fun x y z => _root_.AustinCert.E28770viaDual.ModelPart.TM.law x z y⟩

theorem AustinCert.E28770viaDual.finite_collapse_half : _root_.AustinCert.E28770viaDual.FiniteCollapseHalf :=
  fun M inst op h => @_root_.AustinCert.E28770viaDual.CollapsePart.finite_collapse M inst (fun a b => op b a)
    (fun x y z => h x z y)

theorem AustinCert.E28770viaDual.austin : _root_.AustinCert.E28770viaDual.Austin :=
  ⟨_root_.AustinCert.E28770viaDual.model_half, _root_.AustinCert.E28770viaDual.finite_collapse_half⟩

#print axioms AustinCert.E28770viaDual.austin
#print axioms AustinCert.E28770viaDual.model_half

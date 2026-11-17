/-!
# A term model for  x = (y*(x*(x*x)))*((y*z)*y)  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A78af7376f4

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

/-- rule 1:  (node X0 (node X1 (node X1 X1))) * (node (node X0 X2) X0)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (node (l (r a)) (l (r a))))) ∧ b = (node (node (l a) (r (l b))) (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 (node X1 (node X1 X1))) ∧ b = (node (node X0 X2) X0) :=
  ⟨(l a), (l (r a)), (r (l b)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 (node X1 (node X1 X1))) (node (node X0 X2) X0) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 (node X1 (node X1 X1))) (node X2 (node X2 X2))) * (node X1 (node X0 (node X1 (node X1 X1))))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (node (l (r (l a))) (l (r (l a)))))) (node (l (r a)) (node (l (r a)) (l (r a))))) ∧ b = (node (l (r (l a))) (node (l (l a)) (node (l (r (l a))) (node (l (r (l a))) (l (r (l a)))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node X0 (node X1 (node X1 X1))) (node X2 (node X2 X2))) ∧ b = (node X1 (node X0 (node X1 (node X1 X1)))) :=
  ⟨(l (l a)), (l (r (l a))), (l (r a)), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node X0 (node X1 (node X1 X1))) (node X2 (node X2 X2))) (node X1 (node X0 (node X1 (node X1 X1)))) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r a)) else if c2 a b then (l (r a)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (r a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (r a)) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 (op v0 (op v0 v0))) (op (op v1 v2) v1)) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1003, p1004, p1005, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op v1 (op v0 (node v0 v0))) (op (op v1 v2) v1))
  have hn3 : ¬ c1 v0 (node v0 v0) := by
    intro h
    obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn4 : ¬ c2 v0 (node v0 v0) := by
    intro h
    obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (op v1 (node v0 (node v0 v0))) (op (op v1 v2) v1))
  have hn5 : ¬ c1 v1 (node v0 (node v0 v0)) := by
    intro h
    obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c2 v1 (node v0 (node v0 v0)) := by
    intro h
    obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn5 hn6]
  show v0 = (op (node v1 (node v0 (node v0 v0))) (op (op v1 v2) v1))
  by_cases hm7 : c1 v1 v2
  · obtain ⟨p1018, p1019, p1020, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node p1018 (node p1019 (node p1019 p1019))) = v1 := by grind
    subst e7_0
    have e7_1 : (node (node p1018 p1020) p1018) = v2 := by grind
    subst e7_1
    rw [op_c1 hm7]
    show v0 = (op (node (node p1018 (node p1019 (node p1019 p1019))) (node v0 (node v0 v0))) (op p1019 (node p1018 (node p1019 (node p1019 p1019)))))
    have hn8 : ¬ c1 p1019 (node p1018 (node p1019 (node p1019 p1019))) := by
      intro h
      obtain ⟨p1024, p1025, p1026, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn9 : ¬ c2 p1019 (node p1018 (node p1019 (node p1019 p1019))) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn8 hn9]
    show v0 = (op (node (node p1018 (node p1019 (node p1019 p1019))) (node v0 (node v0 v0))) (node p1019 (node p1018 (node p1019 (node p1019 p1019)))))
    have hn10 : ¬ c1 (node (node p1018 (node p1019 (node p1019 p1019))) (node v0 (node v0 v0))) (node p1019 (node p1018 (node p1019 (node p1019 p1019)))) := by
      intro h
      obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hy11 : c2 (node (node p1018 (node p1019 (node p1019 p1019))) (node v0 (node v0 v0))) (node p1019 (node p1018 (node p1019 (node p1019 p1019)))) := c2_intro p1018 p1019 v0
    rw [op_c2 hn10 hy11]
    show v0 = v0
    rfl
  · by_cases hm12 : c2 v1 v2
    · obtain ⟨p1036, p1037, p1038, ea12, eb12⟩ := c2_elim hm12
      have e12_0 : (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038))) = v1 := by grind
      subst e12_0
      have e12_1 : (node p1037 (node p1036 (node p1037 (node p1037 p1037)))) = v2 := by grind
      subst e12_1
      rw [op_c2 hm7 hm12]
      show v0 = (op (node (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038))) (node v0 (node v0 v0))) (op p1038 (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038)))))
      have hn13 : ¬ c1 p1038 (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038))) := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c2 p1038 (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038))) := by
        intro h
        obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn13 hn14]
      show v0 = (op (node (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038))) (node v0 (node v0 v0))) (node p1038 (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038)))))
      have hn15 : ¬ c1 (node (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038))) (node v0 (node v0 v0))) (node p1038 (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038)))) := by
        intro h
        obtain ⟨p1051, p1052, p1053, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy16 : c2 (node (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038))) (node v0 (node v0 v0))) (node p1038 (node (node p1036 (node p1037 (node p1037 p1037))) (node p1038 (node p1038 p1038)))) := c2_intro (node p1036 (node p1037 (node p1037 p1037))) p1038 v0
      rw [op_c2 hn15 hy16]
      show v0 = v0
      rfl
    · rw [op_free hm7 hm12]
      show v0 = (op (node v1 (node v0 (node v0 v0))) (op (node v1 v2) v1))
      have hn17 : ¬ c1 (node v1 v2) v1 := by
        intro h
        obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn18 : ¬ c2 (node v1 v2) v1 := by
        intro h
        obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn17 hn18]
      show v0 = (op (node v1 (node v0 (node v0 v0))) (node (node v1 v2) v1))
      have hy19 : c1 (node v1 (node v0 (node v0 v0))) (node (node v1 v2) v1) := c1_intro v1 v0 v2
      rw [op_c1 hy19]
      show v0 = v0
      rfl

end MDLab.TermModel.A78af7376f4

#print axioms MDLab.TermModel.A78af7376f4.law

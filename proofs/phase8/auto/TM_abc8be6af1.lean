/-!
# A term model for  x = ((y*((x*x)*(z*w)))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Aabc8be6af1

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

/-- rule 1:  (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) * (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))  ->  (node (node X0 X0) X1) -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))) ∧ b = (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1, a = (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) ∧ b = (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) :=
  ⟨(l a), (r (l (l (r (r a))))), h.1, h.2⟩

theorem c1_intro (X0 X1 : Tr) : c1 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) * (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))) ∧ b = (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) ∧ b = (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) :=
  ⟨(l a), (l (l (l (l (r a))))), (r (l (l (r a)))), (r (r (l (r a)))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) * (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))) ∧ b = (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) ∧ b = (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) :=
  ⟨(l a), (l (r a)), (l (l (r (r a)))), (r (r (r (r (r a))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) := by
  simp [c3, l, r]

/-- rule 4:  (node (node X0 (node (node X1 X1) X2)) X0) * X0  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (l (l a))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node X0 (node (node X1 X1) X2)) X0) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node X0 (node (node X1 X1) X2)) X0) X0 := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (l a) (l a)) (r (l (l (r (r a)))))) else if c2 a b then (l (l (l (l (r a))))) else if c3 a b then (l (l (r (r a)))) else if c4 a b then (l (l (r (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (l a) (l a)) (r (l (l (r (r a)))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l (l (r a))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l (r (r a)))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v2 v3))) v1) v1) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1002, p1003, p1004, p1005, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v0 v0 := by
    intro h
    obtain ⟨p1006, p1007, p1008, p1009, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v0 v0 := by
    intro h
    obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4]
  show v0 = (op (op (op v1 (op (node v0 v0) (op v2 v3))) v1) v1)
  by_cases hm5 : c1 v2 v3
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v2 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v3 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) (node (node p1013 p1013) p1014))) v1) v1)
    have hn6 : ¬ c1 (node v0 v0) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1017, p1018, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node v0 v0) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c3 (node v0 v0) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c4 (node v0 v0) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7 hn8 hn9]
    show v0 = (op (op (op v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1) v1)
    by_cases hm10 : c1 v1 (node (node v0 v0) (node (node p1013 p1013) p1014))
    · obtain ⟨p1030, p1031, ea10, eb10⟩ := c1_elim hm10
      have e10_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))) = v1 := by grind
      subst e10_0
      have e10_1 : (node (node (node v0 v0) (node v0 v0)) p1031) = p1013 := by grind
      subst e10_1
      have e10_2 : (node (node (node v0 v0) (node v0 v0)) p1031) = p1014 := by grind
      subst e10_2
      have e10_3 : (node v0 v0) = p1030 := by grind
      subst e10_3
      rw [op_c1 hm10]
      show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))))
      have hn11 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))) := by
        intro h
        obtain ⟨p1034, p1035, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))) := by
        intro h
        obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))) := by
        intro h
        obtain ⟨p1040, p1041, p1042, p1043, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))) := by
        intro h
        obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))))
      have hn15 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))) := by
        intro h
        obtain ⟨p1047, p1048, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))) := by
        intro h
        obtain ⟨p1049, p1050, p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy17 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node (node v0 v0) (node v0 v0)) p1031)) (node (node (node v0 v0) (node v0 v0)) p1031)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1031) (node v0 v0) v0 p1031
      rw [op_c3 hn15 hn16 hy17]
      show v0 = v0
      rfl
    · by_cases hm18 : c2 v1 (node (node v0 v0) (node (node p1013 p1013) p1014))
      · obtain ⟨p1057, p1058, p1059, p1060, ea18, eb18⟩ := c2_elim hm18
        have e18_0 : (node (node p1057 p1057) p1060) = v0 := by grind
        subst e18_0
        have e18_1 : (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060))) = v1 := by grind
        subst e18_1
        have e18_2 : p1057 = p1013 := by grind
        subst e18_2
        have e18_3 : p1060 = p1014 := by grind
        subst e18_3
        have e18_4 : p1057 = p1058 := by grind
        subst e18_4
        have e18_5 : p1060 = p1059 := by grind
        subst e18_5
        rw [op_c2 hm10 hm18]
        show (node (node p1057 p1057) p1060) = (op (op p1057 (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060)))) (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060))))
        have hn19 : ¬ c1 p1057 (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060))) := by
          intro h
          obtain ⟨p1067, p1068, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn20 : ¬ c2 p1057 (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060))) := by
          intro h
          obtain ⟨p1069, p1070, p1071, p1072, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c3 p1057 (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060))) := by
          intro h
          obtain ⟨p1073, p1074, p1075, p1076, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn22 : ¬ c4 p1057 (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060))) := by
          intro h
          obtain ⟨p1077, p1078, p1079, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn19 hn20 hn21 hn22]
        show (node (node p1057 p1057) p1060) = (op (node p1057 (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060)))) (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060))))
        have hy23 : c1 (node p1057 (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060)))) (node p1057 (node (node (node (node p1057 p1057) p1060) (node (node p1057 p1057) p1060)) (node (node p1057 p1057) p1060))) := c1_intro p1057 p1060
        rw [op_c1 hy23]
        show (node (node p1057 p1057) p1060) = (node (node p1057 p1057) p1060)
        rfl
      · by_cases hm24 : c3 v1 (node (node v0 v0) (node (node p1013 p1013) p1014))
        · obtain ⟨p1082, p1083, p1084, p1085, ea24, eb24⟩ := c3_elim hm24
          have e24_0 : (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))) = v1 := by grind
          subst e24_0
          have e24_1 : (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085)) = p1014 := by grind
          subst e24_1
          have e24_2 : (node v0 v0) = p1083 := by grind
          subst e24_2
          have e24_3 : p1013 = p1084 := by grind
          subst e24_3
          rw [op_c3 hm10 hm18 hm24]
          show v0 = (op (op p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085)))))) (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))))
          have hn25 : ¬ c1 p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))) := by
            intro h
            obtain ⟨p1096, p1097, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn26 : ¬ c2 p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))) := by
            intro h
            obtain ⟨p1098, p1099, p1100, p1101, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn27 : ¬ c3 p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))) := by
            intro h
            obtain ⟨p1102, p1103, p1104, p1105, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn28 : ¬ c4 p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))) := by
            intro h
            obtain ⟨p1106, p1107, p1108, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn25 hn26 hn27 hn28]
          show v0 = (op (node p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085)))))) (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))))
          have hn29 : ¬ c1 (node p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085)))))) (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))) := by
            intro h
            obtain ⟨p1109, p1110, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn30 : ¬ c2 (node p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085)))))) (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))) := by
            intro h
            obtain ⟨p1111, p1112, p1113, p1114, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy31 : c3 (node p1013 (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085)))))) (node p1082 (node (node v0 v0) (node (node p1013 p1013) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085))))) := c3_intro p1013 p1082 v0 (node (node (node v0 v0) (node v0 v0)) p1085)
          rw [op_c3 hn29 hn30 hy31]
          show v0 = v0
          rfl
        · by_cases hm32 : c4 v1 (node (node v0 v0) (node (node p1013 p1013) p1014))
          · obtain ⟨p1119, p1120, p1121, ea32, eb32⟩ := c4_elim hm32
            have e32_0 : (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))) = v1 := by grind
            subst e32_0
            have e32_1 : (node (node v0 v0) (node (node p1013 p1013) p1014)) = p1119 := by grind
            subst e32_1
            rw [op_c4 hm10 hm18 hm24 hm32]
            show v0 = (op (op p1120 (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014)))) (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))))
            have hn33 : ¬ c1 p1120 (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1135, p1136, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn34 : ¬ c2 p1120 (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1137, p1138, p1139, p1140, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn35 : ¬ c3 p1120 (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1141, p1142, p1143, p1144, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn36 : ¬ c4 p1120 (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1145, p1146, p1147, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn33 hn34 hn35 hn36]
            show v0 = (op (node p1120 (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014)))) (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))))
            have hn37 : ¬ c1 (node p1120 (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014)))) (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))) := by
              intro h
              obtain ⟨p1148, p1149, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy38 : c2 (node p1120 (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014)))) (node (node (node (node v0 v0) (node (node p1013 p1013) p1014)) (node (node p1120 p1120) p1121)) (node (node v0 v0) (node (node p1013 p1013) p1014))) := c2_intro p1120 v0 (node (node p1013 p1013) p1014) p1121
            rw [op_c2 hn37 hy38]
            show v0 = v0
            rfl
          · rw [op_free hm10 hm18 hm24 hm32]
            show v0 = (op (op (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1) v1)
            have hn39 : ¬ c1 (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1 := by
              intro h
              obtain ⟨p1154, p1155, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn40 : ¬ c2 (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1 := by
              intro h
              obtain ⟨p1156, p1157, p1158, p1159, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn41 : ¬ c3 (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1 := by
              intro h
              obtain ⟨p1160, p1161, p1162, p1163, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn42 : ¬ c4 (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1 := by
              intro h
              obtain ⟨p1164, p1165, p1166, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn39 hn40 hn41 hn42]
            show v0 = (op (node (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1) v1)
            have hn43 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1) v1 := by
              intro h
              obtain ⟨p1167, p1168, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn44 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1) v1 := by
              intro h
              obtain ⟨p1169, p1170, p1171, p1172, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn45 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1) v1 := by
              intro h
              obtain ⟨p1173, p1174, p1175, p1176, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy46 : c4 (node (node v1 (node (node v0 v0) (node (node p1013 p1013) p1014))) v1) v1 := c4_intro v1 v0 (node (node p1013 p1013) p1014)
            rw [op_c4 hn43 hn44 hn45 hy46]
            show v0 = v0
            rfl
  · by_cases hm47 : c2 v2 v3
    · obtain ⟨p1180, p1181, p1182, p1183, ea47, eb47⟩ := c2_elim hm47
      have e47_0 : (node p1180 (node (node (node (node p1181 p1181) p1182) (node (node p1180 p1180) p1183)) (node (node p1181 p1181) p1182))) = v2 := by grind
      subst e47_0
      have e47_1 : (node (node (node (node p1181 p1181) p1182) (node (node p1180 p1180) p1183)) (node (node p1181 p1181) p1182)) = v3 := by grind
      subst e47_1
      rw [op_c2 hm5 hm47]
      show v0 = (op (op (op v1 (op (node v0 v0) p1181)) v1) v1)
      have hn48 : ¬ c1 (node v0 v0) p1181 := by
        intro h
        obtain ⟨p1190, p1191, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c2 (node v0 v0) p1181 := by
        intro h
        obtain ⟨p1192, p1193, p1194, p1195, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c3 (node v0 v0) p1181 := by
        intro h
        obtain ⟨p1196, p1197, p1198, p1199, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c4 (node v0 v0) p1181 := by
        intro h
        obtain ⟨p1200, p1201, p1202, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn48 hn49 hn50 hn51]
      show v0 = (op (op (op v1 (node (node v0 v0) p1181)) v1) v1)
      by_cases hm52 : c1 v1 (node (node v0 v0) p1181)
      · obtain ⟨p1203, p1204, ea52, eb52⟩ := c1_elim hm52
        have e52_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))) = v1 := by grind
        subst e52_0
        have e52_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)) = p1181 := by grind
        subst e52_1
        have e52_2 : (node v0 v0) = p1203 := by grind
        subst e52_2
        rw [op_c1 hm52]
        show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))))
        have hn53 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))) := by
          intro h
          obtain ⟨p1209, p1210, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))) := by
          intro h
          obtain ⟨p1211, p1212, p1213, p1214, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))) := by
          intro h
          obtain ⟨p1215, p1216, p1217, p1218, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))) := by
          intro h
          obtain ⟨p1219, p1220, p1221, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn53 hn54 hn55 hn56]
        show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))))
        have hn57 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))) := by
          intro h
          obtain ⟨p1222, p1223, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn58 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))) := by
          intro h
          obtain ⟨p1224, p1225, p1226, p1227, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy59 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1204) (node (node (node v0 v0) (node v0 v0)) p1204)) (node (node (node v0 v0) (node v0 v0)) p1204)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1204) (node v0 v0) v0 p1204
        rw [op_c3 hn57 hn58 hy59]
        show v0 = v0
        rfl
      · by_cases hm60 : c2 v1 (node (node v0 v0) p1181)
        · obtain ⟨p1232, p1233, p1234, p1235, ea60, eb60⟩ := c2_elim hm60
          have e60_0 : (node (node p1232 p1232) p1235) = v0 := by grind
          subst e60_0
          have e60_1 : (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235))) = v1 := by grind
          subst e60_1
          have e60_2 : (node (node p1232 p1232) p1235) = p1181 := by grind
          subst e60_2
          have e60_3 : p1232 = p1233 := by grind
          subst e60_3
          have e60_4 : p1235 = p1234 := by grind
          subst e60_4
          rw [op_c2 hm52 hm60]
          show (node (node p1232 p1232) p1235) = (op (op p1232 (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235)))) (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235))))
          have hn61 : ¬ c1 p1232 (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235))) := by
            intro h
            obtain ⟨p1244, p1245, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c2 p1232 (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235))) := by
            intro h
            obtain ⟨p1246, p1247, p1248, p1249, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn63 : ¬ c3 p1232 (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235))) := by
            intro h
            obtain ⟨p1250, p1251, p1252, p1253, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn64 : ¬ c4 p1232 (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235))) := by
            intro h
            obtain ⟨p1254, p1255, p1256, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn61 hn62 hn63 hn64]
          show (node (node p1232 p1232) p1235) = (op (node p1232 (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235)))) (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235))))
          have hy65 : c1 (node p1232 (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235)))) (node p1232 (node (node (node (node p1232 p1232) p1235) (node (node p1232 p1232) p1235)) (node (node p1232 p1232) p1235))) := c1_intro p1232 p1235
          rw [op_c1 hy65]
          show (node (node p1232 p1232) p1235) = (node (node p1232 p1232) p1235)
          rfl
        · by_cases hm66 : c3 v1 (node (node v0 v0) p1181)
          · obtain ⟨p1259, p1260, p1261, p1262, ea66, eb66⟩ := c3_elim hm66
            have e66_0 : (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))) = v1 := by grind
            subst e66_0
            have e66_1 : (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))) = p1181 := by grind
            subst e66_1
            have e66_2 : (node v0 v0) = p1260 := by grind
            subst e66_2
            rw [op_c3 hm52 hm60 hm66]
            show v0 = (op (op p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262)))))) (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))))
            have hn67 : ¬ c1 p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))) := by
              intro h
              obtain ⟨p1275, p1276, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn68 : ¬ c2 p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))) := by
              intro h
              obtain ⟨p1277, p1278, p1279, p1280, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn69 : ¬ c3 p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))) := by
              intro h
              obtain ⟨p1281, p1282, p1283, p1284, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn70 : ¬ c4 p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))) := by
              intro h
              obtain ⟨p1285, p1286, p1287, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn67 hn68 hn69 hn70]
            show v0 = (op (node p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262)))))) (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))))
            have hn71 : ¬ c1 (node p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262)))))) (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))) := by
              intro h
              obtain ⟨p1288, p1289, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn72 : ¬ c2 (node p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262)))))) (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))) := by
              intro h
              obtain ⟨p1290, p1291, p1292, p1293, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy73 : c3 (node p1261 (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262)))))) (node p1259 (node (node v0 v0) (node (node p1261 p1261) (node (node p1259 p1259) (node (node (node v0 v0) (node v0 v0)) p1262))))) := c3_intro p1261 p1259 v0 (node (node (node v0 v0) (node v0 v0)) p1262)
            rw [op_c3 hn71 hn72 hy73]
            show v0 = v0
            rfl
          · by_cases hm74 : c4 v1 (node (node v0 v0) p1181)
            · obtain ⟨p1298, p1299, p1300, ea74, eb74⟩ := c4_elim hm74
              have e74_0 : (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)) = v1 := by grind
              subst e74_0
              have e74_1 : (node (node v0 v0) p1181) = p1298 := by grind
              subst e74_1
              rw [op_c4 hm52 hm60 hm66 hm74]
              show v0 = (op (op p1299 (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181))) (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)))
              have hn75 : ¬ c1 p1299 (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)) := by
                intro h
                obtain ⟨p1316, p1317, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn76 : ¬ c2 p1299 (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)) := by
                intro h
                obtain ⟨p1318, p1319, p1320, p1321, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn77 : ¬ c3 p1299 (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)) := by
                intro h
                obtain ⟨p1322, p1323, p1324, p1325, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn78 : ¬ c4 p1299 (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)) := by
                intro h
                obtain ⟨p1326, p1327, p1328, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn75 hn76 hn77 hn78]
              show v0 = (op (node p1299 (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181))) (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)))
              have hn79 : ¬ c1 (node p1299 (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181))) (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)) := by
                intro h
                obtain ⟨p1329, p1330, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy80 : c2 (node p1299 (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181))) (node (node (node (node v0 v0) p1181) (node (node p1299 p1299) p1300)) (node (node v0 v0) p1181)) := c2_intro p1299 v0 p1181 p1300
              rw [op_c2 hn79 hy80]
              show v0 = v0
              rfl
            · rw [op_free hm52 hm60 hm66 hm74]
              show v0 = (op (op (node v1 (node (node v0 v0) p1181)) v1) v1)
              have hn81 : ¬ c1 (node v1 (node (node v0 v0) p1181)) v1 := by
                intro h
                obtain ⟨p1335, p1336, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn82 : ¬ c2 (node v1 (node (node v0 v0) p1181)) v1 := by
                intro h
                obtain ⟨p1337, p1338, p1339, p1340, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn83 : ¬ c3 (node v1 (node (node v0 v0) p1181)) v1 := by
                intro h
                obtain ⟨p1341, p1342, p1343, p1344, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn84 : ¬ c4 (node v1 (node (node v0 v0) p1181)) v1 := by
                intro h
                obtain ⟨p1345, p1346, p1347, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn81 hn82 hn83 hn84]
              show v0 = (op (node (node v1 (node (node v0 v0) p1181)) v1) v1)
              have hn85 : ¬ c1 (node (node v1 (node (node v0 v0) p1181)) v1) v1 := by
                intro h
                obtain ⟨p1348, p1349, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn86 : ¬ c2 (node (node v1 (node (node v0 v0) p1181)) v1) v1 := by
                intro h
                obtain ⟨p1350, p1351, p1352, p1353, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn87 : ¬ c3 (node (node v1 (node (node v0 v0) p1181)) v1) v1 := by
                intro h
                obtain ⟨p1354, p1355, p1356, p1357, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy88 : c4 (node (node v1 (node (node v0 v0) p1181)) v1) v1 := c4_intro v1 v0 p1181
              rw [op_c4 hn85 hn86 hn87 hy88]
              show v0 = v0
              rfl
    · by_cases hm89 : c3 v2 v3
      · obtain ⟨p1361, p1362, p1363, p1364, ea89, eb89⟩ := c3_elim hm89
        have e89_0 : (node p1361 (node p1362 (node (node p1363 p1363) (node (node p1361 p1361) (node (node p1362 p1362) p1364))))) = v2 := by grind
        subst e89_0
        have e89_1 : (node p1362 (node (node p1363 p1363) (node (node p1361 p1361) (node (node p1362 p1362) p1364)))) = v3 := by grind
        subst e89_1
        rw [op_c3 hm5 hm47 hm89]
        show v0 = (op (op (op v1 (op (node v0 v0) p1363)) v1) v1)
        have hn90 : ¬ c1 (node v0 v0) p1363 := by
          intro h
          obtain ⟨p1375, p1376, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn91 : ¬ c2 (node v0 v0) p1363 := by
          intro h
          obtain ⟨p1377, p1378, p1379, p1380, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn92 : ¬ c3 (node v0 v0) p1363 := by
          intro h
          obtain ⟨p1381, p1382, p1383, p1384, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c4 (node v0 v0) p1363 := by
          intro h
          obtain ⟨p1385, p1386, p1387, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn90 hn91 hn92 hn93]
        show v0 = (op (op (op v1 (node (node v0 v0) p1363)) v1) v1)
        by_cases hm94 : c1 v1 (node (node v0 v0) p1363)
        · obtain ⟨p1388, p1389, ea94, eb94⟩ := c1_elim hm94
          have e94_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))) = v1 := by grind
          subst e94_0
          have e94_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)) = p1363 := by grind
          subst e94_1
          have e94_2 : (node v0 v0) = p1388 := by grind
          subst e94_2
          rw [op_c1 hm94]
          show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))))
          have hn95 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))) := by
            intro h
            obtain ⟨p1398, p1399, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn96 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))) := by
            intro h
            obtain ⟨p1400, p1401, p1402, p1403, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn97 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))) := by
            intro h
            obtain ⟨p1404, p1405, p1406, p1407, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))) := by
            intro h
            obtain ⟨p1408, p1409, p1410, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn95 hn96 hn97 hn98]
          show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))))
          have hn99 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))) := by
            intro h
            obtain ⟨p1411, p1412, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))) := by
            intro h
            obtain ⟨p1413, p1414, p1415, p1416, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy101 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1389) (node (node (node v0 v0) (node v0 v0)) p1389)) (node (node (node v0 v0) (node v0 v0)) p1389)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1389) (node v0 v0) v0 p1389
          rw [op_c3 hn99 hn100 hy101]
          show v0 = v0
          rfl
        · by_cases hm102 : c2 v1 (node (node v0 v0) p1363)
          · obtain ⟨p1421, p1422, p1423, p1424, ea102, eb102⟩ := c2_elim hm102
            have e102_0 : (node (node p1421 p1421) p1424) = v0 := by grind
            subst e102_0
            have e102_1 : (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424))) = v1 := by grind
            subst e102_1
            have e102_2 : (node (node p1421 p1421) p1424) = p1363 := by grind
            subst e102_2
            have e102_3 : p1421 = p1422 := by grind
            subst e102_3
            have e102_4 : p1424 = p1423 := by grind
            subst e102_4
            rw [op_c2 hm94 hm102]
            show (node (node p1421 p1421) p1424) = (op (op p1421 (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424)))) (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424))))
            have hn103 : ¬ c1 p1421 (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424))) := by
              intro h
              obtain ⟨p1437, p1438, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn104 : ¬ c2 p1421 (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424))) := by
              intro h
              obtain ⟨p1439, p1440, p1441, p1442, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c3 p1421 (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424))) := by
              intro h
              obtain ⟨p1443, p1444, p1445, p1446, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c4 p1421 (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424))) := by
              intro h
              obtain ⟨p1447, p1448, p1449, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn103 hn104 hn105 hn106]
            show (node (node p1421 p1421) p1424) = (op (node p1421 (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424)))) (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424))))
            have hy107 : c1 (node p1421 (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424)))) (node p1421 (node (node (node (node p1421 p1421) p1424) (node (node p1421 p1421) p1424)) (node (node p1421 p1421) p1424))) := c1_intro p1421 p1424
            rw [op_c1 hy107]
            show (node (node p1421 p1421) p1424) = (node (node p1421 p1421) p1424)
            rfl
          · by_cases hm108 : c3 v1 (node (node v0 v0) p1363)
            · obtain ⟨p1452, p1453, p1454, p1455, ea108, eb108⟩ := c3_elim hm108
              have e108_0 : (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))) = v1 := by grind
              subst e108_0
              have e108_1 : (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))) = p1363 := by grind
              subst e108_1
              have e108_2 : (node v0 v0) = p1453 := by grind
              subst e108_2
              rw [op_c3 hm94 hm102 hm108]
              show v0 = (op (op p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455)))))) (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))))
              have hn109 : ¬ c1 p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))) := by
                intro h
                obtain ⟨p1472, p1473, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn110 : ¬ c2 p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))) := by
                intro h
                obtain ⟨p1474, p1475, p1476, p1477, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn111 : ¬ c3 p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))) := by
                intro h
                obtain ⟨p1478, p1479, p1480, p1481, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn112 : ¬ c4 p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))) := by
                intro h
                obtain ⟨p1482, p1483, p1484, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn109 hn110 hn111 hn112]
              show v0 = (op (node p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455)))))) (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))))
              have hn113 : ¬ c1 (node p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455)))))) (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))) := by
                intro h
                obtain ⟨p1485, p1486, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn114 : ¬ c2 (node p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455)))))) (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))) := by
                intro h
                obtain ⟨p1487, p1488, p1489, p1490, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy115 : c3 (node p1454 (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455)))))) (node p1452 (node (node v0 v0) (node (node p1454 p1454) (node (node p1452 p1452) (node (node (node v0 v0) (node v0 v0)) p1455))))) := c3_intro p1454 p1452 v0 (node (node (node v0 v0) (node v0 v0)) p1455)
              rw [op_c3 hn113 hn114 hy115]
              show v0 = v0
              rfl
            · by_cases hm116 : c4 v1 (node (node v0 v0) p1363)
              · obtain ⟨p1495, p1496, p1497, ea116, eb116⟩ := c4_elim hm116
                have e116_0 : (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)) = v1 := by grind
                subst e116_0
                have e116_1 : (node (node v0 v0) p1363) = p1495 := by grind
                subst e116_1
                rw [op_c4 hm94 hm102 hm108 hm116]
                show v0 = (op (op p1496 (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363))) (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)))
                have hn117 : ¬ c1 p1496 (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)) := by
                  intro h
                  obtain ⟨p1517, p1518, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn118 : ¬ c2 p1496 (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)) := by
                  intro h
                  obtain ⟨p1519, p1520, p1521, p1522, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn119 : ¬ c3 p1496 (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)) := by
                  intro h
                  obtain ⟨p1523, p1524, p1525, p1526, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn120 : ¬ c4 p1496 (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)) := by
                  intro h
                  obtain ⟨p1527, p1528, p1529, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn117 hn118 hn119 hn120]
                show v0 = (op (node p1496 (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363))) (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)))
                have hn121 : ¬ c1 (node p1496 (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363))) (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)) := by
                  intro h
                  obtain ⟨p1530, p1531, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy122 : c2 (node p1496 (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363))) (node (node (node (node v0 v0) p1363) (node (node p1496 p1496) p1497)) (node (node v0 v0) p1363)) := c2_intro p1496 v0 p1363 p1497
                rw [op_c2 hn121 hy122]
                show v0 = v0
                rfl
              · rw [op_free hm94 hm102 hm108 hm116]
                show v0 = (op (op (node v1 (node (node v0 v0) p1363)) v1) v1)
                have hn123 : ¬ c1 (node v1 (node (node v0 v0) p1363)) v1 := by
                  intro h
                  obtain ⟨p1536, p1537, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn124 : ¬ c2 (node v1 (node (node v0 v0) p1363)) v1 := by
                  intro h
                  obtain ⟨p1538, p1539, p1540, p1541, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn125 : ¬ c3 (node v1 (node (node v0 v0) p1363)) v1 := by
                  intro h
                  obtain ⟨p1542, p1543, p1544, p1545, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn126 : ¬ c4 (node v1 (node (node v0 v0) p1363)) v1 := by
                  intro h
                  obtain ⟨p1546, p1547, p1548, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn123 hn124 hn125 hn126]
                show v0 = (op (node (node v1 (node (node v0 v0) p1363)) v1) v1)
                have hn127 : ¬ c1 (node (node v1 (node (node v0 v0) p1363)) v1) v1 := by
                  intro h
                  obtain ⟨p1549, p1550, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn128 : ¬ c2 (node (node v1 (node (node v0 v0) p1363)) v1) v1 := by
                  intro h
                  obtain ⟨p1551, p1552, p1553, p1554, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn129 : ¬ c3 (node (node v1 (node (node v0 v0) p1363)) v1) v1 := by
                  intro h
                  obtain ⟨p1555, p1556, p1557, p1558, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy130 : c4 (node (node v1 (node (node v0 v0) p1363)) v1) v1 := c4_intro v1 v0 p1363
                rw [op_c4 hn127 hn128 hn129 hy130]
                show v0 = v0
                rfl
      · by_cases hm131 : c4 v2 v3
        · obtain ⟨p1562, p1563, p1564, ea131, eb131⟩ := c4_elim hm131
          have e131_0 : (node (node v3 (node (node p1563 p1563) p1564)) v3) = v2 := by grind
          subst e131_0
          have e131_1 : v3 = p1562 := by grind
          subst e131_1
          rw [op_c4 hm5 hm47 hm89 hm131]
          show v0 = (op (op (op v1 (op (node v0 v0) p1563)) v1) v1)
          have hn132 : ¬ c1 (node v0 v0) p1563 := by
            intro h
            obtain ⟨p1578, p1579, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c2 (node v0 v0) p1563 := by
            intro h
            obtain ⟨p1580, p1581, p1582, p1583, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c3 (node v0 v0) p1563 := by
            intro h
            obtain ⟨p1584, p1585, p1586, p1587, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn135 : ¬ c4 (node v0 v0) p1563 := by
            intro h
            obtain ⟨p1588, p1589, p1590, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn132 hn133 hn134 hn135]
          show v0 = (op (op (op v1 (node (node v0 v0) p1563)) v1) v1)
          by_cases hm136 : c1 v1 (node (node v0 v0) p1563)
          · obtain ⟨p1591, p1592, ea136, eb136⟩ := c1_elim hm136
            have e136_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))) = v1 := by grind
            subst e136_0
            have e136_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)) = p1563 := by grind
            subst e136_1
            have e136_2 : (node v0 v0) = p1591 := by grind
            subst e136_2
            rw [op_c1 hm136]
            show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))))
            have hn137 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))) := by
              intro h
              obtain ⟨p1605, p1606, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn138 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))) := by
              intro h
              obtain ⟨p1607, p1608, p1609, p1610, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn139 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))) := by
              intro h
              obtain ⟨p1611, p1612, p1613, p1614, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))) := by
              intro h
              obtain ⟨p1615, p1616, p1617, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn137 hn138 hn139 hn140]
            show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))))
            have hn141 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))) := by
              intro h
              obtain ⟨p1618, p1619, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn142 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))) := by
              intro h
              obtain ⟨p1620, p1621, p1622, p1623, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy143 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1592) (node (node (node v0 v0) (node v0 v0)) p1592)) (node (node (node v0 v0) (node v0 v0)) p1592)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1592) (node v0 v0) v0 p1592
            rw [op_c3 hn141 hn142 hy143]
            show v0 = v0
            rfl
          · by_cases hm144 : c2 v1 (node (node v0 v0) p1563)
            · obtain ⟨p1628, p1629, p1630, p1631, ea144, eb144⟩ := c2_elim hm144
              have e144_0 : (node (node p1628 p1628) p1631) = v0 := by grind
              subst e144_0
              have e144_1 : (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631))) = v1 := by grind
              subst e144_1
              have e144_2 : (node (node p1628 p1628) p1631) = p1563 := by grind
              subst e144_2
              have e144_3 : p1628 = p1629 := by grind
              subst e144_3
              have e144_4 : p1631 = p1630 := by grind
              subst e144_4
              rw [op_c2 hm136 hm144]
              show (node (node p1628 p1628) p1631) = (op (op p1628 (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631)))) (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631))))
              have hn145 : ¬ c1 p1628 (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631))) := by
                intro h
                obtain ⟨p1648, p1649, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn146 : ¬ c2 p1628 (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631))) := by
                intro h
                obtain ⟨p1650, p1651, p1652, p1653, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn147 : ¬ c3 p1628 (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631))) := by
                intro h
                obtain ⟨p1654, p1655, p1656, p1657, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn148 : ¬ c4 p1628 (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631))) := by
                intro h
                obtain ⟨p1658, p1659, p1660, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn145 hn146 hn147 hn148]
              show (node (node p1628 p1628) p1631) = (op (node p1628 (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631)))) (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631))))
              have hy149 : c1 (node p1628 (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631)))) (node p1628 (node (node (node (node p1628 p1628) p1631) (node (node p1628 p1628) p1631)) (node (node p1628 p1628) p1631))) := c1_intro p1628 p1631
              rw [op_c1 hy149]
              show (node (node p1628 p1628) p1631) = (node (node p1628 p1628) p1631)
              rfl
            · by_cases hm150 : c3 v1 (node (node v0 v0) p1563)
              · obtain ⟨p1663, p1664, p1665, p1666, ea150, eb150⟩ := c3_elim hm150
                have e150_0 : (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))) = v1 := by grind
                subst e150_0
                have e150_1 : (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))) = p1563 := by grind
                subst e150_1
                have e150_2 : (node v0 v0) = p1664 := by grind
                subst e150_2
                rw [op_c3 hm136 hm144 hm150]
                show v0 = (op (op p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666)))))) (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))))
                have hn151 : ¬ c1 p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))) := by
                  intro h
                  obtain ⟨p1687, p1688, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn152 : ¬ c2 p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))) := by
                  intro h
                  obtain ⟨p1689, p1690, p1691, p1692, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn153 : ¬ c3 p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))) := by
                  intro h
                  obtain ⟨p1693, p1694, p1695, p1696, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn154 : ¬ c4 p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))) := by
                  intro h
                  obtain ⟨p1697, p1698, p1699, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn151 hn152 hn153 hn154]
                show v0 = (op (node p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666)))))) (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))))
                have hn155 : ¬ c1 (node p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666)))))) (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))) := by
                  intro h
                  obtain ⟨p1700, p1701, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn156 : ¬ c2 (node p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666)))))) (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))) := by
                  intro h
                  obtain ⟨p1702, p1703, p1704, p1705, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy157 : c3 (node p1665 (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666)))))) (node p1663 (node (node v0 v0) (node (node p1665 p1665) (node (node p1663 p1663) (node (node (node v0 v0) (node v0 v0)) p1666))))) := c3_intro p1665 p1663 v0 (node (node (node v0 v0) (node v0 v0)) p1666)
                rw [op_c3 hn155 hn156 hy157]
                show v0 = v0
                rfl
              · by_cases hm158 : c4 v1 (node (node v0 v0) p1563)
                · obtain ⟨p1710, p1711, p1712, ea158, eb158⟩ := c4_elim hm158
                  have e158_0 : (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)) = v1 := by grind
                  subst e158_0
                  have e158_1 : (node (node v0 v0) p1563) = p1710 := by grind
                  subst e158_1
                  rw [op_c4 hm136 hm144 hm150 hm158]
                  show v0 = (op (op p1711 (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563))) (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)))
                  have hn159 : ¬ c1 p1711 (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)) := by
                    intro h
                    obtain ⟨p1736, p1737, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn160 : ¬ c2 p1711 (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)) := by
                    intro h
                    obtain ⟨p1738, p1739, p1740, p1741, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn161 : ¬ c3 p1711 (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)) := by
                    intro h
                    obtain ⟨p1742, p1743, p1744, p1745, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn162 : ¬ c4 p1711 (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)) := by
                    intro h
                    obtain ⟨p1746, p1747, p1748, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn159 hn160 hn161 hn162]
                  show v0 = (op (node p1711 (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563))) (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)))
                  have hn163 : ¬ c1 (node p1711 (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563))) (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)) := by
                    intro h
                    obtain ⟨p1749, p1750, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy164 : c2 (node p1711 (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563))) (node (node (node (node v0 v0) p1563) (node (node p1711 p1711) p1712)) (node (node v0 v0) p1563)) := c2_intro p1711 v0 p1563 p1712
                  rw [op_c2 hn163 hy164]
                  show v0 = v0
                  rfl
                · rw [op_free hm136 hm144 hm150 hm158]
                  show v0 = (op (op (node v1 (node (node v0 v0) p1563)) v1) v1)
                  have hn165 : ¬ c1 (node v1 (node (node v0 v0) p1563)) v1 := by
                    intro h
                    obtain ⟨p1755, p1756, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn166 : ¬ c2 (node v1 (node (node v0 v0) p1563)) v1 := by
                    intro h
                    obtain ⟨p1757, p1758, p1759, p1760, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn167 : ¬ c3 (node v1 (node (node v0 v0) p1563)) v1 := by
                    intro h
                    obtain ⟨p1761, p1762, p1763, p1764, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn168 : ¬ c4 (node v1 (node (node v0 v0) p1563)) v1 := by
                    intro h
                    obtain ⟨p1765, p1766, p1767, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn165 hn166 hn167 hn168]
                  show v0 = (op (node (node v1 (node (node v0 v0) p1563)) v1) v1)
                  have hn169 : ¬ c1 (node (node v1 (node (node v0 v0) p1563)) v1) v1 := by
                    intro h
                    obtain ⟨p1768, p1769, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn170 : ¬ c2 (node (node v1 (node (node v0 v0) p1563)) v1) v1 := by
                    intro h
                    obtain ⟨p1770, p1771, p1772, p1773, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn171 : ¬ c3 (node (node v1 (node (node v0 v0) p1563)) v1) v1 := by
                    intro h
                    obtain ⟨p1774, p1775, p1776, p1777, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy172 : c4 (node (node v1 (node (node v0 v0) p1563)) v1) v1 := c4_intro v1 v0 p1563
                  rw [op_c4 hn169 hn170 hn171 hy172]
                  show v0 = v0
                  rfl
        · rw [op_free hm5 hm47 hm89 hm131]
          show v0 = (op (op (op v1 (op (node v0 v0) (node v2 v3))) v1) v1)
          have hn173 : ¬ c1 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1781, p1782, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn174 : ¬ c2 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1783, p1784, p1785, p1786, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn175 : ¬ c3 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1787, p1788, p1789, p1790, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn176 : ¬ c4 (node v0 v0) (node v2 v3) := by
            intro h
            obtain ⟨p1791, p1792, p1793, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn173 hn174 hn175 hn176]
          show v0 = (op (op (op v1 (node (node v0 v0) (node v2 v3))) v1) v1)
          by_cases hm177 : c1 v1 (node (node v0 v0) (node v2 v3))
          · obtain ⟨p1794, p1795, ea177, eb177⟩ := c1_elim hm177
            have e177_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))) = v1 := by grind
            subst e177_0
            have e177_1 : (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) = v2 := by grind
            subst e177_1
            have e177_2 : (node (node (node v0 v0) (node v0 v0)) p1795) = v3 := by grind
            subst e177_2
            have e177_3 : (node v0 v0) = p1794 := by grind
            subst e177_3
            rw [op_c1 hm177]
            show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))))
            have hn178 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))) := by
              intro h
              obtain ⟨p1811, p1812, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))) := by
              intro h
              obtain ⟨p1813, p1814, p1815, p1816, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn180 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))) := by
              intro h
              obtain ⟨p1817, p1818, p1819, p1820, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn181 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))) := by
              intro h
              obtain ⟨p1821, p1822, p1823, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn178 hn179 hn180 hn181]
            show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))))
            have hn182 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))) := by
              intro h
              obtain ⟨p1824, p1825, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn183 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))) := by
              intro h
              obtain ⟨p1826, p1827, p1828, p1829, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy184 : c3 (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1795) (node (node (node v0 v0) (node v0 v0)) p1795)) (node (node (node v0 v0) (node v0 v0)) p1795)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p1795) (node v0 v0) v0 p1795
            rw [op_c3 hn182 hn183 hy184]
            show v0 = v0
            rfl
          · by_cases hm185 : c2 v1 (node (node v0 v0) (node v2 v3))
            · obtain ⟨p1834, p1835, p1836, p1837, ea185, eb185⟩ := c2_elim hm185
              have e185_0 : (node (node p1834 p1834) p1837) = v0 := by grind
              subst e185_0
              have e185_1 : (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837))) = v1 := by grind
              subst e185_1
              have e185_2 : (node p1834 p1834) = v2 := by grind
              subst e185_2
              have e185_3 : p1837 = v3 := by grind
              subst e185_3
              have e185_4 : p1834 = p1835 := by grind
              subst e185_4
              have e185_5 : p1837 = p1836 := by grind
              subst e185_5
              rw [op_c2 hm177 hm185]
              show (node (node p1834 p1834) p1837) = (op (op p1834 (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837)))) (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837))))
              have hn186 : ¬ c1 p1834 (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837))) := by
                intro h
                obtain ⟨p1857, p1858, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn187 : ¬ c2 p1834 (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837))) := by
                intro h
                obtain ⟨p1859, p1860, p1861, p1862, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn188 : ¬ c3 p1834 (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837))) := by
                intro h
                obtain ⟨p1863, p1864, p1865, p1866, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c4 p1834 (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837))) := by
                intro h
                obtain ⟨p1867, p1868, p1869, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn186 hn187 hn188 hn189]
              show (node (node p1834 p1834) p1837) = (op (node p1834 (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837)))) (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837))))
              have hy190 : c1 (node p1834 (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837)))) (node p1834 (node (node (node (node p1834 p1834) p1837) (node (node p1834 p1834) p1837)) (node (node p1834 p1834) p1837))) := c1_intro p1834 p1837
              rw [op_c1 hy190]
              show (node (node p1834 p1834) p1837) = (node (node p1834 p1834) p1837)
              rfl
            · by_cases hm191 : c3 v1 (node (node v0 v0) (node v2 v3))
              · obtain ⟨p1872, p1873, p1874, p1875, ea191, eb191⟩ := c3_elim hm191
                have e191_0 : (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))) = v1 := by grind
                subst e191_0
                have e191_1 : (node p1874 p1874) = v2 := by grind
                subst e191_1
                have e191_2 : (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875)) = v3 := by grind
                subst e191_2
                have e191_3 : (node v0 v0) = p1873 := by grind
                subst e191_3
                rw [op_c3 hm177 hm185 hm191]
                show v0 = (op (op p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875)))))) (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))))
                have hn192 : ¬ c1 p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))) := by
                  intro h
                  obtain ⟨p1899, p1900, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn193 : ¬ c2 p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))) := by
                  intro h
                  obtain ⟨p1901, p1902, p1903, p1904, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn194 : ¬ c3 p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))) := by
                  intro h
                  obtain ⟨p1905, p1906, p1907, p1908, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn195 : ¬ c4 p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))) := by
                  intro h
                  obtain ⟨p1909, p1910, p1911, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn192 hn193 hn194 hn195]
                show v0 = (op (node p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875)))))) (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))))
                have hn196 : ¬ c1 (node p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875)))))) (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))) := by
                  intro h
                  obtain ⟨p1912, p1913, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn197 : ¬ c2 (node p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875)))))) (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))) := by
                  intro h
                  obtain ⟨p1914, p1915, p1916, p1917, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy198 : c3 (node p1874 (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875)))))) (node p1872 (node (node v0 v0) (node (node p1874 p1874) (node (node p1872 p1872) (node (node (node v0 v0) (node v0 v0)) p1875))))) := c3_intro p1874 p1872 v0 (node (node (node v0 v0) (node v0 v0)) p1875)
                rw [op_c3 hn196 hn197 hy198]
                show v0 = v0
                rfl
              · by_cases hm199 : c4 v1 (node (node v0 v0) (node v2 v3))
                · obtain ⟨p1922, p1923, p1924, ea199, eb199⟩ := c4_elim hm199
                  have e199_0 : (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))) = v1 := by grind
                  subst e199_0
                  have e199_1 : (node (node v0 v0) (node v2 v3)) = p1922 := by grind
                  subst e199_1
                  rw [op_c4 hm177 hm185 hm191 hm199]
                  show v0 = (op (op p1923 (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3)))) (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))))
                  have hn200 : ¬ c1 p1923 (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p1951, p1952, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn201 : ¬ c2 p1923 (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p1953, p1954, p1955, p1956, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn202 : ¬ c3 p1923 (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p1957, p1958, p1959, p1960, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn203 : ¬ c4 p1923 (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p1961, p1962, p1963, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn200 hn201 hn202 hn203]
                  show v0 = (op (node p1923 (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3)))) (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))))
                  have hn204 : ¬ c1 (node p1923 (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3)))) (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))) := by
                    intro h
                    obtain ⟨p1964, p1965, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy205 : c2 (node p1923 (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3)))) (node (node (node (node v0 v0) (node v2 v3)) (node (node p1923 p1923) p1924)) (node (node v0 v0) (node v2 v3))) := c2_intro p1923 v0 (node v2 v3) p1924
                  rw [op_c2 hn204 hy205]
                  show v0 = v0
                  rfl
                · rw [op_free hm177 hm185 hm191 hm199]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node v2 v3))) v1) v1)
                  have hn206 : ¬ c1 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p1970, p1971, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn207 : ¬ c2 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p1972, p1973, p1974, p1975, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn208 : ¬ c3 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p1976, p1977, p1978, p1979, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn209 : ¬ c4 (node v1 (node (node v0 v0) (node v2 v3))) v1 := by
                    intro h
                    obtain ⟨p1980, p1981, p1982, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn206 hn207 hn208 hn209]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1)
                  have hn210 : ¬ c1 (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1 := by
                    intro h
                    obtain ⟨p1983, p1984, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn211 : ¬ c2 (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1 := by
                    intro h
                    obtain ⟨p1985, p1986, p1987, p1988, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn212 : ¬ c3 (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1 := by
                    intro h
                    obtain ⟨p1989, p1990, p1991, p1992, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy213 : c4 (node (node v1 (node (node v0 v0) (node v2 v3))) v1) v1 := c4_intro v1 v0 (node v2 v3)
                  rw [op_c4 hn210 hn211 hn212 hy213]
                  show v0 = v0
                  rfl

end MDLab.TermModel.Aabc8be6af1

#print axioms MDLab.TermModel.Aabc8be6af1.law

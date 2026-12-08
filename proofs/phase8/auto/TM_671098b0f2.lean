/-!
# A term model for  x = ((y*((x*x)*(z*x)))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A671098b0f2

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

/-- rule 1:  (node (node X0 (node (node X1 X1) X2)) X0) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (l (l a))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node X0 (node (node X1 X1) X2)) X0) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node X0 (node (node X1 X1) X2)) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) * (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))) ∧ b = (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) ∧ b = (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) :=
  ⟨(l a), (l (r a)), (l (l (r (r a)))), (r (r (r (r (r a))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) * (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))) ∧ b = (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) ∧ b = (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) :=
  ⟨(l a), (l (l (l (l (r a))))), (r (l (l (r a)))), (r (r (l (r a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) * (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))  ->  (node (node X0 X0) X1) -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))) ∧ b = (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1, a = (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) ∧ b = (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) :=
  ⟨(l a), (r (l (l (r (r a))))), h.1, h.2⟩

theorem c4_intro (X0 X1 : Tr) : c4 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l a)))) else if c2 a b then (l (l (r (r a)))) else if c3 a b then (l (l (l (l (r a))))) else if c4 a b then (node (node (l a) (l a)) (r (l (l (r (r a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (r (r a)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l (l (l (r a))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (l a) (l a)) (r (l (l (r (r a)))))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v2 v0))) v1) v1) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1003, p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v0 v0 := by
    intro h
    obtain ⟨p1007, p1008, p1009, p1010, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v0 v0 := by
    intro h
    obtain ⟨p1011, p1012, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4]
  show v0 = (op (op (op v1 (op (node v0 v0) (op v2 v0))) v1) v1)
  by_cases hm5 : c1 v2 v0
  · obtain ⟨p1013, p1014, p1015, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node v0 (node (node p1014 p1014) p1015)) v0) = v2 := by grind
    subst e5_0
    have e5_1 : v0 = p1013 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) p1014)) v1) v1)
    have hn6 : ¬ c1 (node v0 v0) p1014 := by
      intro h
      obtain ⟨p1019, p1020, p1021, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node v0 v0) p1014 := by
      intro h
      obtain ⟨p1022, p1023, p1024, p1025, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c3 (node v0 v0) p1014 := by
      intro h
      obtain ⟨p1026, p1027, p1028, p1029, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c4 (node v0 v0) p1014 := by
      intro h
      obtain ⟨p1030, p1031, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7 hn8 hn9]
    show v0 = (op (op (op v1 (node (node v0 v0) p1014)) v1) v1)
    by_cases hm10 : c1 v1 (node (node v0 v0) p1014)
    · obtain ⟨p1032, p1033, p1034, ea10, eb10⟩ := c1_elim hm10
      have e10_0 : (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)) = v1 := by grind
      subst e10_0
      have e10_1 : (node (node v0 v0) p1014) = p1032 := by grind
      subst e10_1
      rw [op_c1 hm10]
      show v0 = (op (op p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014))) (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)))
      have hn11 : ¬ c1 p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)) := by
        intro h
        obtain ⟨p1038, p1039, p1040, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)) := by
        intro h
        obtain ⟨p1041, p1042, p1043, p1044, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)) := by
        intro h
        obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)) := by
        intro h
        obtain ⟨p1049, p1050, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show v0 = (op (node p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014))) (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)))
      have hn15 : ¬ c1 (node p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014))) (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)) := by
        intro h
        obtain ⟨p1051, p1052, p1053, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014))) (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)) := by
        intro h
        obtain ⟨p1054, p1055, p1056, p1057, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy17 : c3 (node p1033 (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014))) (node (node (node (node v0 v0) p1014) (node (node p1033 p1033) p1034)) (node (node v0 v0) p1014)) := c3_intro p1033 v0 p1014 p1034
      rw [op_c3 hn15 hn16 hy17]
      show v0 = v0
      rfl
    · by_cases hm18 : c2 v1 (node (node v0 v0) p1014)
      · obtain ⟨p1062, p1063, p1064, p1065, ea18, eb18⟩ := c2_elim hm18
        have e18_0 : (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))) = v1 := by grind
        subst e18_0
        have e18_1 : (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))) = p1014 := by grind
        subst e18_1
        have e18_2 : (node v0 v0) = p1063 := by grind
        subst e18_2
        rw [op_c2 hm10 hm18]
        show v0 = (op (op p1064 (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065)))))) (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))))
        have hn19 : ¬ c1 p1064 (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))) := by
          intro h
          obtain ⟨p1073, p1074, p1075, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn20 : ¬ c2 p1064 (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))) := by
          intro h
          obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c3 p1064 (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))) := by
          intro h
          obtain ⟨p1080, p1081, p1082, p1083, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn22 : ¬ c4 p1064 (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))) := by
          intro h
          obtain ⟨p1084, p1085, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn19 hn20 hn21 hn22]
        show v0 = (op (node p1064 (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065)))))) (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))))
        have hn23 : ¬ c1 (node p1064 (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065)))))) (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))) := by
          intro h
          obtain ⟨p1086, p1087, p1088, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy24 : c2 (node p1064 (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065)))))) (node p1062 (node (node v0 v0) (node (node p1064 p1064) (node (node p1062 p1062) (node (node (node v0 v0) (node v0 v0)) p1065))))) := c2_intro p1064 p1062 v0 (node (node (node v0 v0) (node v0 v0)) p1065)
        rw [op_c2 hn23 hy24]
        show v0 = v0
        rfl
      · by_cases hm25 : c3 v1 (node (node v0 v0) p1014)
        · obtain ⟨p1093, p1094, p1095, p1096, ea25, eb25⟩ := c3_elim hm25
          have e25_0 : (node (node p1093 p1093) p1096) = v0 := by grind
          subst e25_0
          have e25_1 : (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))) = v1 := by grind
          subst e25_1
          have e25_2 : (node (node p1093 p1093) p1096) = p1014 := by grind
          subst e25_2
          have e25_3 : p1093 = p1094 := by grind
          subst e25_3
          have e25_4 : p1096 = p1095 := by grind
          subst e25_4
          rw [op_c3 hm10 hm18 hm25]
          show (node (node p1093 p1093) p1096) = (op (op p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096)))) (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))))
          have hn26 : ¬ c1 p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))) := by
            intro h
            obtain ⟨p1108, p1109, p1110, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn27 : ¬ c2 p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))) := by
            intro h
            obtain ⟨p1111, p1112, p1113, p1114, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn28 : ¬ c3 p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))) := by
            intro h
            obtain ⟨p1115, p1116, p1117, p1118, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn29 : ¬ c4 p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))) := by
            intro h
            obtain ⟨p1119, p1120, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn26 hn27 hn28 hn29]
          show (node (node p1093 p1093) p1096) = (op (node p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096)))) (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))))
          have hn30 : ¬ c1 (node p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096)))) (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))) := by
            intro h
            obtain ⟨p1121, p1122, p1123, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm31 : c2 (node p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096)))) (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096)))
          · obtain ⟨p1124, p1125, p1126, p1127, ea31, eb31⟩ := c2_elim hm31
            have e31_0 : (node (node p1093 p1093) p1127) = p1096 := by grind
            subst e31_0
            have e31_1 : p1093 = p1124 := by grind
            subst e31_1
            have e31_2 : p1093 = p1125 := by grind
            subst e31_2
            have e31_3 : (node (node p1093 p1093) (node (node p1093 p1093) p1127)) = p1126 := by grind
            subst e31_3
            rw [op_c2 hn30 hm31]
            show (node (node p1093 p1093) (node (node p1093 p1093) p1127)) = (node (node p1093 p1093) (node (node p1093 p1093) p1127))
            rfl
          · have hn32 : ¬ c3 (node p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096)))) (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))) := by
              intro h
              obtain ⟨p1139, p1140, p1141, p1142, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy33 : c4 (node p1093 (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096)))) (node p1093 (node (node (node (node p1093 p1093) p1096) (node (node p1093 p1093) p1096)) (node (node p1093 p1093) p1096))) := c4_intro p1093 p1096
            rw [op_c4 hn30 hm31 hn32 hy33]
            show (node (node p1093 p1093) p1096) = (node (node p1093 p1093) p1096)
            rfl
        · by_cases hm34 : c4 v1 (node (node v0 v0) p1014)
          · obtain ⟨p1145, p1146, ea34, eb34⟩ := c4_elim hm34
            have e34_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))) = v1 := by grind
            subst e34_0
            have e34_1 : (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)) = p1014 := by grind
            subst e34_1
            have e34_2 : (node v0 v0) = p1145 := by grind
            subst e34_2
            rw [op_c4 hm10 hm18 hm25 hm34]
            show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p1146) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))))
            have hn35 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p1146) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))) := by
              intro h
              obtain ⟨p1160, p1161, p1162, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn36 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p1146) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))) := by
              intro h
              obtain ⟨p1163, p1164, p1165, p1166, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn37 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p1146) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))) := by
              intro h
              obtain ⟨p1167, p1168, p1169, p1170, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn38 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p1146) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))) := by
              intro h
              obtain ⟨p1171, p1172, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn35 hn36 hn37 hn38]
            show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))))
            have hn39 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))) := by
              intro h
              obtain ⟨p1173, p1174, p1175, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy40 : c2 (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1146) (node (node (node v0 v0) (node v0 v0)) p1146)) (node (node (node v0 v0) (node v0 v0)) p1146)))) := c2_intro (node (node (node v0 v0) (node v0 v0)) p1146) (node v0 v0) v0 p1146
            rw [op_c2 hn39 hy40]
            show v0 = v0
            rfl
          · rw [op_free hm10 hm18 hm25 hm34]
            show v0 = (op (op (node v1 (node (node v0 v0) p1014)) v1) v1)
            have hn41 : ¬ c1 (node v1 (node (node v0 v0) p1014)) v1 := by
              intro h
              obtain ⟨p1180, p1181, p1182, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn42 : ¬ c2 (node v1 (node (node v0 v0) p1014)) v1 := by
              intro h
              obtain ⟨p1183, p1184, p1185, p1186, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn43 : ¬ c3 (node v1 (node (node v0 v0) p1014)) v1 := by
              intro h
              obtain ⟨p1187, p1188, p1189, p1190, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn44 : ¬ c4 (node v1 (node (node v0 v0) p1014)) v1 := by
              intro h
              obtain ⟨p1191, p1192, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn41 hn42 hn43 hn44]
            show v0 = (op (node (node v1 (node (node v0 v0) p1014)) v1) v1)
            have hy45 : c1 (node (node v1 (node (node v0 v0) p1014)) v1) v1 := c1_intro v1 v0 p1014
            rw [op_c1 hy45]
            show v0 = v0
            rfl
  · by_cases hm46 : c2 v2 v0
    · obtain ⟨p1196, p1197, p1198, p1199, ea46, eb46⟩ := c2_elim hm46
      have e46_0 : (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = v0 := by grind
      subst e46_0
      have e46_1 : (node p1196 (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) = v2 := by grind
      subst e46_1
      rw [op_c2 hm5 hm46]
      show (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = (op (op (op v1 (op (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1) v1)
      have hn47 : ¬ c1 (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198 := by
        intro h
        obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c2 (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198 := by
        intro h
        obtain ⟨p1210, p1211, p1212, p1213, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c3 (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198 := by
        intro h
        obtain ⟨p1214, p1215, p1216, p1217, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c4 (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198 := by
        intro h
        obtain ⟨p1218, p1219, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn47 hn48 hn49 hn50]
      show (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = (op (op (op v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1) v1)
      by_cases hm51 : c1 v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)
      · obtain ⟨p1220, p1221, p1222, ea51, eb51⟩ := c1_elim hm51
        have e51_0 : (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) = v1 := by grind
        subst e51_0
        have e51_1 : (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) = p1220 := by grind
        subst e51_1
        rw [op_c1 hm51]
        show (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = (op (op p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198))) (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)))
        have hn52 : ¬ c1 p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) := by
          intro h
          obtain ⟨p1229, p1230, p1231, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn53 : ¬ c2 p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) := by
          intro h
          obtain ⟨p1232, p1233, p1234, p1235, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c3 p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) := by
          intro h
          obtain ⟨p1236, p1237, p1238, p1239, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c4 p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) := by
          intro h
          obtain ⟨p1240, p1241, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn52 hn53 hn54 hn55]
        show (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = (op (node p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198))) (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)))
        have hn56 : ¬ c1 (node p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198))) (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) := by
          intro h
          obtain ⟨p1242, p1243, p1244, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c2 (node p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198))) (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) := by
          intro h
          obtain ⟨p1245, p1246, p1247, p1248, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy58 : c3 (node p1221 (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198))) (node (node (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) (node (node p1221 p1221) p1222)) (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) := c3_intro p1221 (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) p1198 p1222
        rw [op_c3 hn56 hn57 hy58]
        show (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))
        rfl
      · have hn59 : ¬ c2 v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) := by
          intro h
          obtain ⟨p1253, p1254, p1255, p1256, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c3 v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) := by
          intro h
          obtain ⟨p1257, p1258, p1259, p1260, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn61 : ¬ c4 v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198) := by
          intro h
          obtain ⟨p1261, p1262, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hm51 hn59 hn60 hn61]
        show (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = (op (op (node v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1) v1)
        have hn62 : ¬ c1 (node v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1 := by
          intro h
          obtain ⟨p1263, p1264, p1265, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn63 : ¬ c2 (node v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1 := by
          intro h
          obtain ⟨p1266, p1267, p1268, p1269, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn64 : ¬ c3 (node v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1 := by
          intro h
          obtain ⟨p1270, p1271, p1272, p1273, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn65 : ¬ c4 (node v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1 := by
          intro h
          obtain ⟨p1274, p1275, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn62 hn63 hn64 hn65]
        show (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = (op (node (node v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1) v1)
        have hy66 : c1 (node (node v1 (node (node (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))) p1198)) v1) v1 := c1_intro v1 (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) p1198
        rw [op_c1 hy66]
        show (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199)))) = (node p1197 (node (node p1198 p1198) (node (node p1196 p1196) (node (node p1197 p1197) p1199))))
        rfl
    · by_cases hm67 : c3 v2 v0
      · obtain ⟨p1279, p1280, p1281, p1282, ea67, eb67⟩ := c3_elim hm67
        have e67_0 : (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = v0 := by grind
        subst e67_0
        have e67_1 : (node p1279 (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) = v2 := by grind
        subst e67_1
        rw [op_c3 hm5 hm46 hm67]
        show (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = (op (op (op v1 (op (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1) v1)
        have hn68 : ¬ c1 (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280 := by
          intro h
          obtain ⟨p1294, p1295, p1296, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c2 (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280 := by
          intro h
          obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn70 : ¬ c3 (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280 := by
          intro h
          obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c4 (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280 := by
          intro h
          obtain ⟨p1305, p1306, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn68 hn69 hn70 hn71]
        show (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = (op (op (op v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1) v1)
        by_cases hm72 : c1 v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)
        · obtain ⟨p1307, p1308, p1309, ea72, eb72⟩ := c1_elim hm72
          have e72_0 : (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) = v1 := by grind
          subst e72_0
          have e72_1 : (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) = p1307 := by grind
          subst e72_1
          rw [op_c1 hm72]
          show (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = (op (op p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280))) (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)))
          have hn73 : ¬ c1 p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) := by
            intro h
            obtain ⟨p1320, p1321, p1322, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn74 : ¬ c2 p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) := by
            intro h
            obtain ⟨p1323, p1324, p1325, p1326, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn75 : ¬ c3 p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) := by
            intro h
            obtain ⟨p1327, p1328, p1329, p1330, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn76 : ¬ c4 p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) := by
            intro h
            obtain ⟨p1331, p1332, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn73 hn74 hn75 hn76]
          show (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = (op (node p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280))) (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)))
          have hn77 : ¬ c1 (node p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280))) (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) := by
            intro h
            obtain ⟨p1333, p1334, p1335, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn78 : ¬ c2 (node p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280))) (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) := by
            intro h
            obtain ⟨p1336, p1337, p1338, p1339, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy79 : c3 (node p1308 (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280))) (node (node (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) (node (node p1308 p1308) p1309)) (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) := c3_intro p1308 (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) p1280 p1309
          rw [op_c3 hn77 hn78 hy79]
          show (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))
          rfl
        · have hn80 : ¬ c2 v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) := by
            intro h
            obtain ⟨p1344, p1345, p1346, p1347, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn81 : ¬ c3 v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) := by
            intro h
            obtain ⟨p1348, p1349, p1350, p1351, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn82 : ¬ c4 v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280) := by
            intro h
            obtain ⟨p1352, p1353, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm72 hn80 hn81 hn82]
          show (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = (op (op (node v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1) v1)
          have hn83 : ¬ c1 (node v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1 := by
            intro h
            obtain ⟨p1354, p1355, p1356, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn84 : ¬ c2 (node v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1 := by
            intro h
            obtain ⟨p1357, p1358, p1359, p1360, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn85 : ¬ c3 (node v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1 := by
            intro h
            obtain ⟨p1361, p1362, p1363, p1364, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn86 : ¬ c4 (node v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1 := by
            intro h
            obtain ⟨p1365, p1366, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn83 hn84 hn85 hn86]
          show (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = (op (node (node v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1) v1)
          have hy87 : c1 (node (node v1 (node (node (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))) p1280)) v1) v1 := c1_intro v1 (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) p1280
          rw [op_c1 hy87]
          show (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281)) = (node (node (node (node p1280 p1280) p1281) (node (node p1279 p1279) p1282)) (node (node p1280 p1280) p1281))
          rfl
      · by_cases hm88 : c4 v2 v0
        · obtain ⟨p1370, p1371, ea88, eb88⟩ := c4_elim hm88
          have e88_0 : (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = v0 := by grind
          subst e88_0
          have e88_1 : (node p1370 (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) = v2 := by grind
          subst e88_1
          rw [op_c4 hm5 hm46 hm67 hm88]
          show (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = (op (op (op v1 (op (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1) v1)
          have hn89 : ¬ c1 (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371) := by
            intro h
            obtain ⟨p1385, p1386, p1387, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn90 : ¬ c2 (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371) := by
            intro h
            obtain ⟨p1388, p1389, p1390, p1391, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn91 : ¬ c3 (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371) := by
            intro h
            obtain ⟨p1392, p1393, p1394, p1395, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn92 : ¬ c4 (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371) := by
            intro h
            obtain ⟨p1396, p1397, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn89 hn90 hn91 hn92]
          show (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = (op (op (op v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1) v1)
          by_cases hm93 : c1 v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))
          · obtain ⟨p1398, p1399, p1400, ea93, eb93⟩ := c1_elim hm93
            have e93_0 : (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) = v1 := by grind
            subst e93_0
            have e93_1 : (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) = p1398 := by grind
            subst e93_1
            rw [op_c1 hm93]
            show (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = (op (op p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)))) (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))))
            have hn94 : ¬ c1 p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) := by
              intro h
              obtain ⟨p1415, p1416, p1417, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn95 : ¬ c2 p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) := by
              intro h
              obtain ⟨p1418, p1419, p1420, p1421, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn96 : ¬ c3 p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) := by
              intro h
              obtain ⟨p1422, p1423, p1424, p1425, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn97 : ¬ c4 p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) := by
              intro h
              obtain ⟨p1426, p1427, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn94 hn95 hn96 hn97]
            show (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = (op (node p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)))) (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))))
            have hn98 : ¬ c1 (node p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)))) (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) := by
              intro h
              obtain ⟨p1428, p1429, p1430, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn99 : ¬ c2 (node p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)))) (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) := by
              intro h
              obtain ⟨p1431, p1432, p1433, p1434, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy100 : c3 (node p1399 (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)))) (node (node (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) (node (node p1399 p1399) p1400)) (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) := c3_intro p1399 (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node (node p1370 p1370) p1371) p1400
            rw [op_c3 hn98 hn99 hy100]
            show (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))
            rfl
          · have hn101 : ¬ c2 v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) := by
              intro h
              obtain ⟨p1439, p1440, p1441, p1442, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn102 : ¬ c3 v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) := by
              intro h
              obtain ⟨p1443, p1444, p1445, p1446, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn103 : ¬ c4 v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371)) := by
              intro h
              obtain ⟨p1447, p1448, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm93 hn101 hn102 hn103]
            show (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = (op (op (node v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1) v1)
            have hn104 : ¬ c1 (node v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1 := by
              intro h
              obtain ⟨p1449, p1450, p1451, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c2 (node v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1 := by
              intro h
              obtain ⟨p1452, p1453, p1454, p1455, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c3 (node v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1 := by
              intro h
              obtain ⟨p1456, p1457, p1458, p1459, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c4 (node v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1 := by
              intro h
              obtain ⟨p1460, p1461, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn104 hn105 hn106 hn107]
            show (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = (op (node (node v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1) v1)
            have hy108 : c1 (node (node v1 (node (node (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))) (node (node p1370 p1370) p1371))) v1) v1 := c1_intro v1 (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) (node (node p1370 p1370) p1371)
            rw [op_c1 hy108]
            show (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371))) = (node p1370 (node (node (node (node p1370 p1370) p1371) (node (node p1370 p1370) p1371)) (node (node p1370 p1370) p1371)))
            rfl
        · rw [op_free hm5 hm46 hm67 hm88]
          show v0 = (op (op (op v1 (op (node v0 v0) (node v2 v0))) v1) v1)
          have hn109 : ¬ c1 (node v0 v0) (node v2 v0) := by
            intro h
            obtain ⟨p1465, p1466, p1467, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c2 (node v0 v0) (node v2 v0) := by
            intro h
            obtain ⟨p1468, p1469, p1470, p1471, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn111 : ¬ c3 (node v0 v0) (node v2 v0) := by
            intro h
            obtain ⟨p1472, p1473, p1474, p1475, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c4 (node v0 v0) (node v2 v0) := by
            intro h
            obtain ⟨p1476, p1477, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn109 hn110 hn111 hn112]
          show v0 = (op (op (op v1 (node (node v0 v0) (node v2 v0))) v1) v1)
          by_cases hm113 : c1 v1 (node (node v0 v0) (node v2 v0))
          · obtain ⟨p1478, p1479, p1480, ea113, eb113⟩ := c1_elim hm113
            have e113_0 : (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))) = v1 := by grind
            subst e113_0
            have e113_1 : (node (node v0 v0) (node v2 v0)) = p1478 := by grind
            subst e113_1
            rw [op_c1 hm113]
            show v0 = (op (op p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0)))) (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))))
            have hn114 : ¬ c1 p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))) := by
              intro h
              obtain ⟨p1497, p1498, p1499, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn115 : ¬ c2 p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))) := by
              intro h
              obtain ⟨p1500, p1501, p1502, p1503, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn116 : ¬ c3 p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))) := by
              intro h
              obtain ⟨p1504, p1505, p1506, p1507, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn117 : ¬ c4 p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))) := by
              intro h
              obtain ⟨p1508, p1509, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn114 hn115 hn116 hn117]
            show v0 = (op (node p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0)))) (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))))
            have hn118 : ¬ c1 (node p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0)))) (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))) := by
              intro h
              obtain ⟨p1510, p1511, p1512, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn119 : ¬ c2 (node p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0)))) (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))) := by
              intro h
              obtain ⟨p1513, p1514, p1515, p1516, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy120 : c3 (node p1479 (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0)))) (node (node (node (node v0 v0) (node v2 v0)) (node (node p1479 p1479) p1480)) (node (node v0 v0) (node v2 v0))) := c3_intro p1479 v0 (node v2 v0) p1480
            rw [op_c3 hn118 hn119 hy120]
            show v0 = v0
            rfl
          · have hn121 : ¬ c2 v1 (node (node v0 v0) (node v2 v0)) := by
              intro h
              obtain ⟨p1521, p1522, p1523, p1524, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn122 : ¬ c3 v1 (node (node v0 v0) (node v2 v0)) := by
              intro h
              obtain ⟨p1525, p1526, p1527, p1528, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn123 : ¬ c4 v1 (node (node v0 v0) (node v2 v0)) := by
              intro h
              obtain ⟨p1529, p1530, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm113 hn121 hn122 hn123]
            show v0 = (op (op (node v1 (node (node v0 v0) (node v2 v0))) v1) v1)
            have hn124 : ¬ c1 (node v1 (node (node v0 v0) (node v2 v0))) v1 := by
              intro h
              obtain ⟨p1531, p1532, p1533, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn125 : ¬ c2 (node v1 (node (node v0 v0) (node v2 v0))) v1 := by
              intro h
              obtain ⟨p1534, p1535, p1536, p1537, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn126 : ¬ c3 (node v1 (node (node v0 v0) (node v2 v0))) v1 := by
              intro h
              obtain ⟨p1538, p1539, p1540, p1541, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn127 : ¬ c4 (node v1 (node (node v0 v0) (node v2 v0))) v1 := by
              intro h
              obtain ⟨p1542, p1543, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn124 hn125 hn126 hn127]
            show v0 = (op (node (node v1 (node (node v0 v0) (node v2 v0))) v1) v1)
            have hy128 : c1 (node (node v1 (node (node v0 v0) (node v2 v0))) v1) v1 := c1_intro v1 v0 (node v2 v0)
            rw [op_c1 hy128]
            show v0 = v0
            rfl

end MDLab.TermModel.A671098b0f2

#print axioms MDLab.TermModel.A671098b0f2.law

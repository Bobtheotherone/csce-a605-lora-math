/-!
# E5837 (x = y*(x*(y*((z*y)*y)))) holds in the trace-tree magma
Clause 1 + corrected Clause 2.  Core Lean 4 only; no `sorry`, no `native_decide`.

* `S`, `C` are defined as a mutual *inductive* predicate, i.e. exactly the least fixed point.
* `IsOp op` says: `op a b = o` whenever `C a b o`, and `op a b = <a,b>` when no `C a b _`.
* We prove: `C` is functional, an `IsOp` operation exists and is unique, and every `IsOp`
  operation satisfies E5837 for all trees x y z.
-/

inductive T where
  | atom : Nat → T
  | node : T → T → T
  deriving DecidableEq

namespace T

def sz : T → Nat
  | atom _ => 1
  | node a b => sz a + sz b + 1

mutual
/-- `S a b o`  iff  `o = <a,b>`  or  `C a b o`. -/
inductive S : T → T → T → Prop where
  | free (a b : T) : S a b (node a b)
  | exc {a b o : T} : C a b o → S a b o

/-- Least relation closed under Clause 1 and (corrected) Clause 2. -/
inductive C : T → T → T → Prop where
  /-- Clause 1: S(z,y,h1) ∧ S(h1,y,h2) ⇒ C(y, <x,<y,h2>>, x) -/
  | c1 (x y z h1 h2 : T) : S z y h1 → S h1 y h2 → C y (node x (node y h2)) x
  /-- Clause 2 (P = <h3,h4>, Q = <P,<P,h5>>): S(P,Q,P) ∧ S(P,Q,P) ∧ S(h3,<Q,P>,Q) ⇒ C(Q,Q,h3) -/
  | c2 (h3 h4 h5 : T) :
      S (node h3 h4) (node (node h3 h4) (node (node h3 h4) h5)) (node h3 h4) →
      S (node h3 h4) (node (node h3 h4) (node (node h3 h4) h5)) (node h3 h4) →
      S h3 (node (node (node h3 h4) (node (node h3 h4) h5)) (node h3 h4))
           (node (node h3 h4) (node (node h3 h4) h5)) →
      C (node (node h3 h4) (node (node h3 h4) h5))
        (node (node h3 h4) (node (node h3 h4) h5)) h3
end

/-! ## Inversion and size lemmas -/

theorem S_inv {a b o : T} (h : S a b o) : o = node a b ∨ C a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc hc => exact Or.inr hc

theorem C_inv {a b o : T} (h : C a b o) :
    (∃ z h1 h2, b = node o (node a h2) ∧ S z a h1 ∧ S h1 a h2) ∨
    (∃ h4 h5, a = node (node o h4) (node (node o h4) h5) ∧ b = a) := by
  cases h with
  | c1 x y z h1 h2 s1 s2 => exact Or.inl ⟨z, h1, h2, rfl, s1, s2⟩
  | c2 h3 h4 h5 _ _ _ => exact Or.inr ⟨h4, h5, rfl, rfl⟩

/-- the output of an exceptional product is a proper subtree of the right argument -/
theorem C_out_lt {a b o : T} (h : C a b o) : sz o < sz b := by
  cases h with
  | c1 x y z h1 h2 _ _ => simp only [sz] <;> omega
  | c2 h3 h4 h5 _ _ _ => simp only [sz] <;> omega

theorem S_not_self {a b : T} : ¬ S a b b := by
  intro h
  rcases S_inv h with h | h
  · have hs := congrArg sz h; simp only [sz] at hs <;> omega
  · have := C_out_lt h; omega

/-! ## (1) Functionality -/

theorem C_fun {a b o1 o2 : T} (h1 : C a b o1) (h2 : C a b o2) : o1 = o2 := by
  rcases C_inv h1 with ⟨_, _, k1, hb1, _, _⟩ | ⟨p1, q1, ha1, hb1⟩ <;>
  rcases C_inv h2 with ⟨_, _, k2, hb2, _, _⟩ | ⟨p2, q2, ha2, hb2⟩
  · rw [hb1] at hb2; exact (T.node.inj hb2).1
  · rw [hb2] at hb1; have hs := congrArg sz hb1; simp only [sz] at hs <;> omega
  · rw [hb1] at hb2; have hs := congrArg sz hb2; simp only [sz] at hs <;> omega
  · rw [ha1] at ha2; exact (T.node.inj (T.node.inj ha2).1).1

/-! ## The operation -/

def IsOp (op : T → T → T) : Prop :=
  (∀ a b o, C a b o → op a b = o) ∧ (∀ a b, (¬ ∃ o, C a b o) → op a b = node a b)

theorem exists_op : ∃ op, IsOp op := by
  refine ⟨fun a b => @dite _ (∃ o, C a b o) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => node a b), ?_, ?_⟩
  · intro a b o hc
    show @dite _ (∃ o, C a b o) (Classical.propDecidable _) _ _ = o
    split
    · next h => exact C_fun (Classical.choose_spec h) hc
    · next h => exact absurd ⟨o, hc⟩ h
  · intro a b hn
    show @dite _ (∃ o, C a b o) (Classical.propDecidable _) _ _ = node a b
    split
    · next h => exact absurd h hn
    · rfl

theorem op_unique {op1 op2 : T → T → T} (h1 : IsOp op1) (h2 : IsOp op2) : op1 = op2 := by
  funext a b
  rcases Classical.em (∃ o, C a b o) with ⟨o, hc⟩ | hn
  · rw [h1.1 a b o hc, h2.1 a b o hc]
  · rw [h1.2 a b hn, h2.2 a b hn]

theorem op_S {op : T → T → T} (hop : IsOp op) (a b : T) : S a b (op a b) := by
  rcases Classical.em (∃ o, C a b o) with ⟨o, hc⟩ | hn
  · rw [hop.1 a b o hc]; exact S.exc hc
  · rw [hop.2 a b hn]; exact S.free a b

/-! ## (3) The law -/

/-- the impossible sub-case h2 = <h1,y> with h1 = x, w = y -/
theorem contra_i {x y z z' h1' : T} (s1 : S z y x) (sa : S z' x h1') (sb : S h1' x y) :
    False := by
  rcases S_inv sb with hy | hc
  · -- y = <h1',x>
    rcases S_inv s1 with hx | hc1
    · have e1 := congrArg sz hy; have e2 := congrArg sz hx
      simp only [sz] at e1 e2 <;> omega
    · rcases C_inv hc1 with ⟨z0, k0, w0, hb, _, _⟩ | ⟨p, q, ha, hb⟩
      · rw [hy] at hb; injection hb with e1 e2
        rw [e1] at sa; exact S_not_self sa
      · rw [hy] at hb; rw [ha] at hb
        injection hb with e1 e2
        have hs := congrArg sz e2; simp only [sz] at hs <;> omega
  · -- C h1' x y, so |y| < |x|
    have hlt := C_out_lt hc
    rcases S_inv s1 with hx | hc1
    · rcases C_inv hc with ⟨z0, k0, w1, hb, _, _⟩ | ⟨p, q, ha, hb⟩
      · rw [hx] at hb; injection hb with e1 e2
        rcases S_inv sa with hh | hc2
        · rw [hh] at e2; have hs := congrArg sz e2; simp only [sz] at hs <;> omega
        · rcases C_inv hc2 with ⟨z3, k3, w2, hb3, _, _⟩ | ⟨p3, q3, ha3, hb3⟩
          · rw [hx] at hb3; injection hb3 with e3 e4
            rw [e1] at e3
            rw [← e3] at e2
            have hs := congrArg sz e2; simp only [sz] at hs <;> omega
          · rw [ha3] at hb3; rw [hx] at hb3
            injection hb3 with e3 e4
            rw [e2] at e4
            injection e4 with e5 _
            have hs := congrArg sz e5; simp only [sz] at hs <;> omega
      · rw [ha] at hb; rw [hx] at hb
        injection hb with e1 e2
        have hs := congrArg sz e2; simp only [sz] at hs <;> omega
    · have := C_out_lt hc1; omega

theorem law_core {op : T → T → T} (hop : IsOp op) (x y z h1 h2 : T)
    (s1 : S z y h1) (s2 : S h1 y h2) : op y (op x (op y h2)) = x := by
  -- step 3: y*h2 is always free
  have e3 : op y h2 = node y h2 := by
    apply hop.2
    rintro ⟨o, hc⟩
    rcases C_inv hc with ⟨_, _, k, hb, _, _⟩ | ⟨p, q, ha, hb⟩
    · rcases S_inv s2 with h | h
      · rw [h] at hb; injection hb with _ e
        have hs := congrArg sz e; simp only [sz] at hs <;> omega
      · have := C_out_lt h; rw [hb] at this; simp only [sz] at this <;> omega
    · rcases S_inv s2 with h | h
      · rw [hb] at h; have hs := congrArg sz h; simp only [sz] at hs <;> omega
      · have := C_out_lt h; rw [hb] at this; omega
  rw [e3]
  -- step 4: x*<y,h2>
  rcases Classical.em (∃ o, C x (node y h2) o) with ⟨o, hc⟩ | hn
  · rw [hop.1 _ _ _ hc]
    rcases C_inv hc with ⟨z', h1', w, hb, sa, sb⟩ | ⟨p, q, ha, hb⟩
    · -- Clause 1 at step 4:  h2 = <x,w>, w ∈ E(x), h4 = y; need y*y = x
      injection hb with eyo eh2
      rw [← eyo]
      apply hop.1
      rcases S_inv s2 with h | h
      · exfalso
        rw [eh2] at h; injection h with ex ew
        rw [← ex] at s1; rw [ew] at sb
        exact contra_i s1 sa sb
      · rcases C_inv h with ⟨z2, k2, w', hy, sa2, sb2⟩ | ⟨p2, q2, ha2, hb2⟩
        · rcases S_inv s1 with g | g
          · exfalso; rw [g] at hy; have hs := congrArg sz hy; simp only [sz] at hs <;> omega
          · rcases C_inv g with ⟨z3, k3, w'', hy2, sa3, sb3⟩ | ⟨p3, q3, ha3, hb3⟩
            · -- y = <<x,w>,<<x,w>,w'>> : Clause 2 fires, y*y = x
              have hy' := hy
              rw [hy2] at hy'
              injection hy' with e1 _
              rw [e1, eh2] at sa2 sb2
              rw [hy, e1, eh2]
              exact C.c2 x w w' (S.exc (C.c1 _ _ _ _ _ sa2 sb2)) (S.exc (C.c1 _ _ _ _ _ sa2 sb2))
                (S.exc (C.c1 _ _ _ _ _ sa sb))
            · exfalso
              rw [ha3] at hb3; rw [hy] at hb3
              injection hb3 with _ e2; injection e2 with e3 _
              have hs := congrArg sz e3; simp only [sz] at hs <;> omega
        · exfalso; rw [← hb2] at s1; exact S_not_self s1
    · -- Clause 2 at step 4: impossible
      exfalso
      rw [ha] at hb; injection hb with e1 e2
      rw [← e1] at e2
      rcases S_inv s2 with h | h
      · rw [e2] at h; injection h with e3 _
        rw [← e3] at s1; exact S_not_self s1
      · have := C_out_lt h; rw [e2] at this; simp only [sz] at this <;> omega
  · -- step 4 free: h4 = <x,<y,h2>>, and Clause 1 gives y*h4 = x
    rw [hop.2 _ _ hn]
    exact hop.1 _ _ _ (C.c1 x y z h1 h2 s1 s2)

/-- **Main theorem.** Every operation satisfying the specification (and one exists, and it
is unique) satisfies E5837 for all trees. -/
theorem E5837 {op : T → T → T} (hop : IsOp op) (x y z : T) :
    x = op y (op x (op y (op (op z y) y))) :=
  (law_core hop x y z (op z y) (op (op z y) y) (op_S hop z y) (op_S hop (op z y) y)).symm

theorem E5837_model : ∃ op : T → T → T, IsOp op ∧ ∀ x y z : T, x = op y (op x (op y (op (op z y) y))) :=
  let ⟨op, hop⟩ := exists_op
  ⟨op, hop, E5837 hop⟩

/-! ## Sanity: Clause 2 is not vacuous, and it is essential -/

abbrev ta : T := atom 0
abbrev tw : T := node (node ta ta) ta          -- w  ∈ E(a)
abbrev tX : T := node ta tw                     -- X = <a,w>
abbrev tw' : T := node (node ta tX) tX          -- w' ∈ E(X)
abbrev ty : T := node tX (node tX tw')          -- y = <X,<X,w'>>  (16 pairings)

/-- Clause 2 fires: y*y = a. -/
theorem clause2_fires {op : T → T → T} (hop : IsOp op) : op ty ty = ta :=
  hop.1 _ _ _ (C.c2 ta tw tw'
    (S.exc (C.c1 tX tX ta (node ta tX) tw' (S.free _ _) (S.free _ _)))
    (S.exc (C.c1 tX tX ta (node ta tX) tw' (S.free _ _) (S.free _ _)))
    (S.exc (C.c1 ty ta ta (node ta ta) tw (S.free _ _) (S.free _ _))))

end T

/-! Control: the model with Clause 1 only (equivalently, with a Clause 2 whose premises can
never hold) violates E5837 at x = a, z = X, y = <X,<X,w'>>. -/
namespace Ctl
open T

mutual
inductive S1 : T → T → T → Prop where
  | free (a b : T) : S1 a b (node a b)
  | exc {a b o : T} : C1 a b o → S1 a b o
inductive C1 : T → T → T → Prop where
  | c1 (x y z h1 h2 : T) : S1 z y h1 → S1 h1 y h2 → C1 y (node x (node y h2)) x
end

def IsOp1 (op : T → T → T) : Prop :=
  (∀ a b o, C1 a b o → op a b = o) ∧ (∀ a b, (¬ ∃ o, C1 a b o) → op a b = node a b)

theorem C1_inv {a b o : T} (h : C1 a b o) :
    ∃ z h1 h2, b = node o (node a h2) ∧ S1 z a h1 ∧ S1 h1 a h2 := by
  cases h with
  | c1 x y z h1 h2 s1 s2 => exact ⟨z, h1, h2, rfl, s1, s2⟩

theorem fails {op : T → T → T} (hop : IsOp1 op) :
    op ty (op ta (op ty (op (op tX ty) ty))) ≠ ta := by
  have e1 : op tX ty = tX :=
    hop.1 _ _ _ (C1.c1 tX tX ta (node ta tX) tw' (S1.free _ _) (S1.free _ _))
  have e3 : op ty tX = node ty tX := by
    apply hop.2; rintro ⟨o, hc⟩
    obtain ⟨_, _, h2, hb, _, _⟩ := C1_inv hc
    have hs := congrArg sz hb; simp only [sz] at hs <;> omega
  have e4 : op ta (node ty tX) = ty :=
    hop.1 _ _ _ (C1.c1 ty ta ta (node ta ta) tw (S1.free _ _) (S1.free _ _))
  have e5 : op ty ty = node ty ty := by
    apply hop.2; rintro ⟨o, hc⟩
    obtain ⟨_, _, h2, hb, _, _⟩ := C1_inv hc
    have hs := congrArg sz hb; simp only [sz] at hs <;> omega
  rw [e1, e1, e3, e4, e5]
  intro h; cases h

end Ctl

#print axioms T.E5837_model
#print axioms T.op_unique
#print axioms T.clause2_fires
#print axioms Ctl.fails

/-
  E11205 :  x = y ◇ ((y ◇ (x ◇ y)) ◇ (z ◇ y))      in the "trace-tree magma".

  Carrier: finite binary trees over atoms `Nat`, free pairing `pair`.
  Least fixed point, as a mutual inductive predicate:
    S a b o  :<->  o = <a,b>  \/  C a b o
    C a b o  :<->  exists x y z w u, a = y, b = <<y,w>,u>, o = x, S x y w, S z y u
  Operation: a ◇ b = the (unique) o with C a b o, otherwise <a,b>.
  Core Lean only; no sorry, no native_decide.
-/

inductive Tree where
  | atom : Nat → Tree
  | pair : Tree → Tree → Tree
  deriving DecidableEq, Repr

namespace Tree
def size : Tree → Nat
  | atom _ => 1
  | pair l r => size l + size r + 1
end Tree

open Tree

/-! ## The least fixed point (inductive = least) -/
mutual
  inductive S : Tree → Tree → Tree → Prop where
    | free (a b : Tree) : S a b (pair a b)
    | exc {a b o : Tree} : C a b o → S a b o
  inductive C : Tree → Tree → Tree → Prop where
    | mk {x y z w u : Tree} : S x y w → S z y u → C y (pair (pair y w) u) x
end

theorem C_inv {a b o : Tree} (h : C a b o) :
    ∃ w u z, b = pair (pair a w) u ∧ S o a w ∧ S z a u := by
  cases h with
  | mk h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩

theorem S_inv {a b o : Tree} (h : S a b o) : o = pair a b ∨ C a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc hc => exact Or.inr hc

theorem S_iff (a b o : Tree) : S a b o ↔ o = pair a b ∨ C a b o := by
  constructor
  · exact S_inv
  · rintro (rfl | h)
    · exact S.free a b
    · exact S.exc h

/-- the defining clause of C, literally as in the specification -/
theorem C_iff (a b o : Tree) :
    C a b o ↔ ∃ x y z w u, a = y ∧ b = pair (pair y w) u ∧ o = x ∧ S x y w ∧ S z y u := by
  constructor
  · intro h
    obtain ⟨w, u, z, hb, h1, h2⟩ := C_inv h
    exact ⟨o, a, z, w, u, rfl, hb, rfl, h1, h2⟩
  · rintro ⟨x, y, z, w, u, rfl, rfl, rfl, h1, h2⟩
    exact C.mk h1 h2

/-- (S,C) is the LEAST pair of relations closed under the two rules. -/
theorem lfp_least (S' C' : Tree → Tree → Tree → Prop)
    (hfree : ∀ a b, S' a b (pair a b))
    (hexc : ∀ {a b o}, C' a b o → S' a b o)
    (hmk : ∀ {x y z w u}, S' x y w → S' z y u → C' y (pair (pair y w) u) x) :
    (∀ a b o, S a b o → S' a b o) ∧ (∀ a b o, C a b o → C' a b o) :=
  ⟨fun _ _ _ h => S.rec (motive_1 := fun a b o _ => S' a b o) (motive_2 := fun a b o _ => C' a b o)
      (fun a b => hfree a b) (fun _ ih => hexc ih) (fun _ _ ih1 ih2 => hmk ih1 ih2) h,
   fun _ _ _ h => C.rec (motive_1 := fun a b o _ => S' a b o) (motive_2 := fun a b o _ => C' a b o)
      (fun a b => hfree a b) (fun _ ih => hexc ih) (fun _ _ ih1 ih2 => hmk ih1 ih2) h⟩

/-- Lemma 1: in C a b o both a and the output o are strictly smaller than b. -/
theorem C_size {a b o : Tree} (h : C a b o) : size a < size b ∧ size o < size b := by
  obtain ⟨w, u, z, rfl, h1, -⟩ := C_inv h
  rcases S_inv h1 with rfl | h1
  · simp only [size]; omega
  · obtain ⟨w', u', z', rfl, -, -⟩ := C_inv h1
    simp only [size]; omega

/-- (1) C is functional. -/
theorem C_func {a b o o' : Tree} (h : C a b o) (h' : C a b o') : o = o' := by
  obtain ⟨w, u, z, rfl, h1, -⟩ := C_inv h
  obtain ⟨w2, u2, z2, hb, h2, -⟩ := C_inv h'
  injection hb with hb1 _
  injection hb1 with _ hw
  subst hw
  rcases S_inv h1 with e1 | c1 <;> rcases S_inv h2 with e2 | c2
  · rw [e1] at e2
    injection e2
  · have := (C_size c2).2
    rw [e1] at this; simp only [size] at this; omega
  · have := (C_size c1).2
    rw [e2] at this; simp only [size] at this; omega
  · obtain ⟨_, _, _, ha, -, -⟩ := C_inv c1
    obtain ⟨_, _, _, ha', -, -⟩ := C_inv c2
    rw [ha] at ha'
    injection ha' with h3 _
    injection h3

/-! ## (2) Decidable recursive characterization (structural recursion on the 2nd argument) -/

/-- left-left subtree (identity on other shapes; only used on C-shaped inputs) -/
def ll : Tree → Tree
  | atom k => atom k
  | pair (atom k) r => pair (atom k) r
  | pair (pair z _) _ => z

def rightIs : Tree → Tree → Bool
  | atom _, _ => false
  | pair _ r, y => decide (r = y)

/-- cB a b o decides C a b o.  Recursive calls have 2nd argument a', a proper subtree of b. -/
def cB : Tree → Tree → Tree → Bool
  | _, atom _, _ => false
  | _, pair (atom _) _, _ => false
  | a, pair (pair a' w) u, o =>
      decide (a' = a) && (decide (w = pair o a') || cB o a' w) &&
        (rightIs u a' || cB (ll a') a' u)

theorem cB_iff_aux : ∀ n b, size b ≤ n → ∀ a o, (cB a b o = true ↔ C a b o) := by
  intro n
  induction n with
  | zero =>
    intro b hb
    cases b <;> simp only [size] at hb <;> omega
  | succ n ih =>
    intro b hb a o
    cases b with
    | atom k =>
      constructor
      · intro h; simp [cB] at h
      · intro h; obtain ⟨_, _, _, hb', -, -⟩ := C_inv h; cases hb'
    | pair l u =>
      cases l with
      | atom k =>
        constructor
        · intro h; simp [cB] at h
        · intro h; obtain ⟨_, _, _, hb', -, -⟩ := C_inv h
          injection hb' with hl _
          cases hl
      | pair a' w =>
        have ha : size a' ≤ n := by simp only [size] at hb; omega
        simp only [cB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨rfl, h1⟩, h2⟩
          have hS1 : S o a' w := by
            rcases h1 with rfl | h1
            · exact S.free _ _
            · exact S.exc ((ih a' ha o w).mp h1)
          have hS2 : ∃ z, S z a' u := by
            rcases h2 with h2 | h2
            · cases u with
              | atom _ => simp [rightIs] at h2
              | pair z r =>
                simp only [rightIs, decide_eq_true_eq] at h2
                subst h2
                exact ⟨z, S.free _ _⟩
            · exact ⟨ll a', S.exc ((ih a' ha _ u).mp h2)⟩
          obtain ⟨z, hz⟩ := hS2
          exact C.mk hS1 hz
        · intro h
          obtain ⟨w0, u0, z, hb', h1, h2⟩ := C_inv h
          injection hb' with hb1 hb2
          injection hb1 with ha' hw
          subst ha' hw hb2
          refine ⟨⟨rfl, ?_⟩, ?_⟩
          · rcases S_inv h1 with e | c
            · exact Or.inl e
            · exact Or.inr ((ih _ ha o _).mpr c)
          · rcases S_inv h2 with e | c
            · left; subst e; simp [rightIs]
            · right
              obtain ⟨_, _, _, ha2, -, -⟩ := C_inv c
              have hll : ll a' = z := by rw [ha2]; rfl
              rw [hll]
              exact (ih _ ha z _).mpr c

theorem cB_iff (a b o : Tree) : cB a b o = true ↔ C a b o :=
  cB_iff_aux (size b) b (Nat.le_refl _) a o

instance (a b o : Tree) : Decidable (C a b o) := decidable_of_iff _ (cB_iff a b o)
instance (a b o : Tree) : Decidable (S a b o) := decidable_of_iff _ (S_iff a b o).symm

/-! ## The operation -/

/-- the only possible output coming from a free S-fact  w = <o,a>  inside  b = <<a,w>,u> -/
def cand1 : Tree → Tree
  | atom k => atom k
  | pair (atom k) _ => atom k
  | pair (pair _ (atom k)) _ => atom k
  | pair (pair _ (pair o _)) _ => o

def op (a b : Tree) : Tree :=
  if cB a b (cand1 b) then cand1 b
  else if cB a b (ll a) then ll a
  else pair a b

theorem C_cand {a b o : Tree} (h : C a b o) : o = cand1 b ∨ o = ll a := by
  obtain ⟨w, u, z, rfl, h1, -⟩ := C_inv h
  rcases S_inv h1 with rfl | c
  · left; rfl
  · right
    obtain ⟨_, _, _, rfl, -, -⟩ := C_inv c
    rfl

theorem op_spec (a b : Tree) :
    C a b (op a b) ∨ ((∀ o, ¬ C a b o) ∧ op a b = pair a b) := by
  unfold op
  split
  · rename_i h1; exact Or.inl ((cB_iff _ _ _).mp h1)
  · rename_i h1
    split
    · rename_i h2; exact Or.inl ((cB_iff _ _ _).mp h2)
    · rename_i h2
      refine Or.inr ⟨fun o ho => ?_, rfl⟩
      rcases C_cand ho with rfl | rfl
      · exact h1 ((cB_iff _ _ _).mpr ho)
      · exact h2 ((cB_iff _ _ _).mpr ho)

theorem op_of_C {a b o : Tree} (h : C a b o) : op a b = o := by
  rcases op_spec a b with h' | ⟨hn, _⟩
  · exact C_func h' h
  · exact absurd h (hn o)

theorem op_free {a b : Tree} (hn : ∀ o, ¬ C a b o) : op a b = pair a b := by
  rcases op_spec a b with h' | ⟨_, he⟩
  · exact absurd h' (hn _)
  · exact he

/-- a ◇ b is exactly as specified: the C-value if there is one, else the free pair -/
theorem op_eq_iff (a b o : Tree) :
    op a b = o ↔ (C a b o ∨ ((∀ o', ¬ C a b o') ∧ o = pair a b)) := by
  constructor
  · rintro rfl
    rcases op_spec a b with h | ⟨hn, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn, he⟩
  · rintro (h | ⟨hn, rfl⟩)
    · exact op_of_C h
    · exact op_free hn

theorem S_op (a b : Tree) : S a b (op a b) := by
  rcases op_spec a b with h' | ⟨_, he⟩
  · exact S.exc h'
  · rw [he]; exact S.free a b

/-! ## (3) The law -/

theorem not_S_self (z y : Tree) : ¬ S z y y := by
  intro h
  rcases S_inv h with e | c
  · have := congrArg size e; simp only [size] at this; omega
  · have := (C_size c).2; omega

/-- Lemma 2: y ◇ (x ◇ y) is always free. -/
theorem lemma2 (x y : Tree) : op y (op x y) = pair y (op x y) := by
  apply op_free
  intro o hC
  rcases op_spec x y with hxy | ⟨_, he⟩
  · -- x ◇ y exceptional: then |x◇y| < |y| < |x◇y|
    have h1 := (C_size hxy).2
    have h2 := (C_size hC).1
    omega
  · -- x ◇ y = <x,y> free: C y <x,y> o forces <x,y> = <<y,W>,y> and some S Z y y
    rw [he] at hC
    obtain ⟨W, U, Z, hb, -, hZ⟩ := C_inv hC
    injection hb with _ hU
    subst hU
    exact not_S_self Z y hZ

/-- Lemma 3: <y,w> ◇ (z ◇ y) is always free. -/
theorem lemma3 (y w z : Tree) : op (pair y w) (op z y) = pair (pair y w) (op z y) := by
  apply op_free
  intro o hC
  rcases op_spec z y with hzy | ⟨_, he⟩
  · -- z ◇ y exceptional: |z◇y| < |y| < |<y,w>| < |z◇y|
    have h1 := (C_size hzy).2
    have h2 := (C_size hC).1
    simp only [size] at h2
    omega
  · rw [he] at hC
    obtain ⟨W, U, Z, hb, -, hZ⟩ := C_inv hC
    injection hb with _ hU
    subst hU
    -- hZ : S Z (pair y w) y
    rcases S_inv hZ with e | c
    · have := congrArg size e; simp only [size] at this; omega
    · obtain ⟨W', U', Z', hb', hS, -⟩ := C_inv c
      injection hb' with hy _
      -- hy : y = pair Z W',  hS : S y Z W'
      rcases S_inv hS with e2 | c2
      · rw [e2] at hy
        have := congrArg size hy; simp only [size] at this; omega
      · have h3 := (C_size c2).1
        have := congrArg size hy; simp only [size] at this; omega

/-- E11205 holds in the trace-tree magma, for all trees. -/
theorem E11205 (x y z : Tree) : op y (op (op y (op x y)) (op z y)) = x := by
  rw [lemma2 x y, lemma3 y (op x y) z]
  exact op_of_C (C.mk (S_op x y) (S_op z y))

#print axioms lfp_least
#print axioms C_func
#print axioms cB_iff
#print axioms op_eq_iff
#print axioms E11205

-- sanity evaluation (not part of the proof)
def a0 : Tree := atom 0
def a1 : Tree := atom 1
-- y = <<a,<b,a>>,<a,a>> : a ◇ y = b  (exceptional)
#eval op a0 (pair (pair a0 (pair a1 a0)) (pair a0 a0))
#eval op a1 (pair (pair a0 (pair a1 a0)) (pair a0 a0))


/-! ## Cross-check: Lean `op` vs the Python oracle on exported cases (not part of the proof) -/
partial def parseT : List Char → Option (Tree × List Char)
  | 'P' :: rest =>
    match parseT rest with
    | some (l, r1) =>
      match parseT r1 with
      | some (r, r2) => some (Tree.pair l r, r2)
      | none => none
    | none => none
  | c :: rest => if c.isDigit then some (Tree.atom (c.toNat - '0'.toNat), rest) else none
  | [] => none

def parseFull (s : String) : Option Tree :=
  match parseT s.toList with
  | some (t, []) => some t
  | _ => none

def checkLine (s : String) : Bool :=
  match s.splitOn ";" with
  | [sa, sb, sr] =>
    match parseFull sa, parseFull sb, parseFull sr with
    | some a, some b, some r => op a b == r
    | _, _, _ => false
  | _ => false

def isExcLine (s : String) : Bool :=
  match s.splitOn ";" with
  | [sa, sb, sr] =>
    match parseFull sa, parseFull sb, parseFull sr with
    | some a, some b, some r => r != Tree.pair a b
    | _, _, _ => false
  | _ => false

#eval show IO Unit from do
  let s ← IO.FS.readFile "C:\\Users\\dimen\\AppData\\Local\\Temp\\claude\\19cd19359377df48\\f5ce81ed-2ce6-42cd-abe2-11f701434e24\\scratchpad\\verify_E11205\\lean_cases.txt"
  let ls := (s.splitOn "\n").filter (fun l => l != "")
  let bad := ls.filter (fun l => !checkLine l)
  let nexc := ls.filter isExcLine
  IO.println s!"Lean op vs Python op: {ls.length} cases ({nexc.length} exceptional), {bad.length} mismatches"
  for l in bad.take 5 do IO.println l

/-!
# ClauseReflect: kernel-checked clause models by reflection

Swarm role B2, 2026-11-20 (report: lab/research/swarm_20261120/B2.md).  Core Lean 4 only (no Mathlib).
One soundness theorem (`check_sound`), proved once; each law is then certified by kernel evaluation of the
Boolean criterion `check` with `decide +kernel` (never `native_decide`).

## Objects
* `Tree`: finite binary trees over `Nat` atoms (the carrier).
* `Term V`: patterns over variables `V` with one binary constructor `node`.
* A clause `S(p1,q1,h1) & ... => C(pL,pR,pO)`; a program `P` is a list of clauses.
* `S P`, `C P`: the least relations closed under
    `S a b (node a b)`,   `C a b o → S a b o`,
    and, for a clause of `P` and an instance `θ` whose premises hold under `S`, `C (pL θ) (pR θ) (pO θ)`.
* `op P a b`: an output `o` with `C P a b o` if one exists (unique when `P` is functional), else `node a b`.
  So `(Tree, op P)` is a magma, nontrivial since `atom 0 ≠ atom 1`.

## The criterion `check fuel br P x t m0 m1 k τ`
The law is `x = t` with `t = node t0 t1`.  The marked terms `m0`, `m1` (erasing to `t0`, `t1`) say for each
inner node below the root whether it is `free` (must evaluate to its free pair) or `opq` (opaque).
1. `funcCheck`: each clause's head output variables occur in its head inputs, and the heads of two
   distinct clauses (renamed apart) do not unify.  Then `C P` is functional (`funcCheck_sound`).
2. `explore`: walks the inner nodes in post-order.  Every law subterm `u` has an atom `atomOf u` whose
   meaning (`sigStar`) is the actual value of `u`; clause copies `cl u j v` mean the instance chosen
   when clause `j` fires at `u`.  At a free node `u = u0*u1` every clause head, renamed apart, must fail
   to unify (`clash`, with occurs check) with `(atomOf u0, atomOf u1)` together with the constraints `E`
   collected so far; then `atomOf u = node (atomOf u0) (atomOf u1)` joins `E`.  At an opaque node, in
   branching mode (`br = true`), the walk splits into the free case and one case per clause (inputs and
   output equated with that clause's copy) and must succeed in every case that does not clash; with
   `br = false` opaque nodes add nothing (this is the NO-OVERLAP criterion).
3. `rootOK`: the clause `P[k]`, instantiated by `τ`, has head inputs equal to the symbolic values of
   `t0`, `t1` (`MTm.sym`: law variables, free pairs, opaque atoms) and output `x`; each instantiated
   premise is raw (`h = <p,q>`) or the fact `(sym a, sym b, atom)` of an opaque node.

## Main theorem
`check_sound : check fuel br P x t m0 m1 k τ = true → ∀ ρ, t.eval (op P) ρ = ρ x`.
Clash soundness needs only one direction of Robinson unification (failure ⇒ no unifier), so no
termination or most-general-unifier argument is involved; running out of fuel answers `false`.
-/

namespace ClauseReflect

/-! ## Trees and terms -/

inductive Tree where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq

def Tree.size : Tree → Nat
  | .atom _ => 1
  | .node a b => a.size + b.size + 1

inductive Term (V : Type) where
  | var : V → Term V
  | node : Term V → Term V → Term V
  deriving DecidableEq

namespace Term
variable {V W : Type}

def inst (σ : V → Tree) : Term V → Tree
  | var v => σ v
  | node a b => Tree.node (inst σ a) (inst σ b)

def eval (f : Tree → Tree → Tree) (ρ : V → Tree) : Term V → Tree
  | var v => ρ v
  | node a b => f (eval f ρ a) (eval f ρ b)

def map (g : V → W) : Term V → Term W
  | var v => var (g v)
  | node a b => node (map g a) (map g b)

def bind (τ : V → Term W) : Term V → Term W
  | var v => τ v
  | node a b => node (bind τ a) (bind τ b)

def occurs [DecidableEq V] (v : V) : Term V → Bool
  | var w => decide (v = w)
  | node a b => occurs v a || occurs v b

def allV (p : V → Bool) : Term V → Bool
  | var v => p v
  | node a b => allV p a && allV p b

def mirror : Term V → Term V
  | var v => var v
  | node a b => node (mirror b) (mirror a)

theorem inst_map (g : V → W) (σ : W → Tree) :
    ∀ t : Term V, (map g t).inst σ = t.inst (fun v => σ (g v))
  | var _ => rfl
  | node a b => by simp only [map, inst, inst_map g σ a, inst_map g σ b]

theorem inst_bind (τ : V → Term W) (σ : W → Tree) :
    ∀ t : Term V, (bind τ t).inst σ = t.inst (fun v => (τ v).inst σ)
  | var _ => rfl
  | node a b => by simp only [bind, inst, inst_bind τ σ a, inst_bind τ σ b]

theorem eval_mirror (f : Tree → Tree → Tree) (ρ : V → Tree) :
    ∀ t : Term V, (mirror t).eval f ρ = t.eval (fun a b => f b a) ρ
  | var _ => rfl
  | node a b => by simp only [mirror, eval, eval_mirror f ρ a, eval_mirror f ρ b]

theorem inst_congr [DecidableEq V] {σ σ' : V → Tree} :
    ∀ t : Term V, (∀ v, t.occurs v = true → σ v = σ' v) → t.inst σ = t.inst σ'
  | var v, h => h v (by simp [occurs])
  | node a b, h => by
      simp only [inst]
      rw [inst_congr a (fun v hv => h v (by simp [occurs, hv])),
          inst_congr b (fun v hv => h v (by simp [occurs, hv]))]

theorem inst_agree [DecidableEq V] {σ σ' : V → Tree} :
    ∀ t : Term V, t.inst σ = t.inst σ' → ∀ v, t.occurs v = true → σ v = σ' v
  | var w, h, v, hv => by
      simp only [occurs, decide_eq_true_eq] at hv
      subst hv
      exact h
  | node a b, h, v, hv => by
      simp only [inst, Tree.node.injEq] at h
      simp only [occurs, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · exact inst_agree a h.1 v hv
      · exact inst_agree b h.2 v hv

theorem allV_occurs [DecidableEq V] {p : V → Bool} :
    ∀ {t : Term V}, t.allV p = true → ∀ v, t.occurs v = true → p v = true
  | var w, h, v, hv => by
      simp only [occurs, decide_eq_true_eq] at hv
      subst hv
      exact h
  | node a b, h, v, hv => by
      simp only [allV, Bool.and_eq_true] at h
      simp only [occurs, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · exact allV_occurs h.1 v hv
      · exact allV_occurs h.2 v hv

end Term

/-! ## Lists by index -/

def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => nth l n

theorem nth_mem {α : Type} : ∀ {l : List α} {n : Nat} {a : α}, nth l n = some a → a ∈ l
  | [], _, _, h => by simp [nth] at h
  | b :: l, 0, a, h => by
      simp only [nth, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
  | b :: l, n + 1, a, h => List.mem_cons_of_mem b (nth_mem (l := l) (n := n) h)

theorem mem_nth {α : Type} : ∀ {l : List α} {a : α}, a ∈ l → ∃ n, nth l n = some a
  | [], _, h => by simp at h
  | b :: l, a, h => by
      rcases List.mem_cons.mp h with h | h
      · exact ⟨0, by simp [nth, h]⟩
      · obtain ⟨n, hn⟩ := mem_nth h
        exact ⟨n + 1, hn⟩

def allIdx {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, a :: l => f i a && allIdx f (i + 1) l

theorem allIdx_sound {α : Type} {f : Nat → α → Bool} :
    ∀ {i : Nat} {l : List α}, allIdx f i l = true → ∀ n a, nth l n = some a → f (i + n) a = true
  | _, [], _, n, a, hn => by simp [nth] at hn
  | i, b :: l, h, 0, a, hn => by
      simp only [allIdx, Bool.and_eq_true] at h
      simp only [nth, Option.some.injEq] at hn
      subst hn
      simpa using h.1
  | i, b :: l, h, n + 1, a, hn => by
      simp only [allIdx, Bool.and_eq_true] at h
      have := allIdx_sound h.2 n a hn
      rw [show i + (n + 1) = i + 1 + n by omega]
      exact this

/-! ## Unification failure (one direction of Robinson's algorithm) -/

section Unif
variable {V : Type} [DecidableEq V]

abbrev Eqn (V : Type) := Term V × Term V

def subst1 (v : V) (s : Term V) : Term V → Term V
  | .var w => if v = w then s else .var w
  | .node a b => .node (subst1 v s a) (subst1 v s b)

def substEqs (v : V) (s : Term V) : List (Eqn V) → List (Eqn V)
  | [] => []
  | e :: E => (subst1 v s e.1, subst1 v s e.2) :: substEqs v s E

/-- `clash n E = true` certifies that the equations `E` have no solution in finite trees.
`false` means "not shown" (a solution may exist, or the fuel ran out). -/
def clash : Nat → List (Eqn V) → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | n + 1, (.node a b, .node c d) :: E => clash n ((a, c) :: (b, d) :: E)
  | n + 1, (.var v, .var w) :: E => if v = w then clash n E else clash n (substEqs v (.var w) E)
  | n + 1, (.var v, .node a b) :: E =>
      if (Term.node a b).occurs v then true else clash n (substEqs v (.node a b) E)
  | n + 1, (.node a b, .var v) :: E =>
      if (Term.node a b).occurs v then true else clash n (substEqs v (.node a b) E)

def Solves (σ : V → Tree) (E : List (Eqn V)) : Prop := ∀ e ∈ E, e.1.inst σ = e.2.inst σ

omit [DecidableEq V] in
theorem solves_cons {σ : V → Tree} {e : Eqn V} {E : List (Eqn V)} :
    Solves σ (e :: E) ↔ e.1.inst σ = e.2.inst σ ∧ Solves σ E := by
  constructor
  · intro h
    exact ⟨h e (List.mem_cons_self), fun e' he' => h e' (List.mem_cons_of_mem e he')⟩
  · rintro ⟨h1, h2⟩ e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h1
    · exact h2 e' he'

omit [DecidableEq V] in
theorem solves_append {σ : V → Tree} {E F : List (Eqn V)} (h1 : Solves σ E) (h2 : Solves σ F) :
    Solves σ (E ++ F) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h1 e he
  · exact h2 e he

theorem inst_subst1 {σ : V → Tree} {v : V} {s : Term V} (h : σ v = s.inst σ) :
    ∀ t : Term V, (subst1 v s t).inst σ = t.inst σ
  | .var w => by
      unfold subst1
      split
      · next hvw =>
          subst hvw
          exact h.symm
      · rfl
  | .node a b => by simp only [subst1, Term.inst, inst_subst1 h a, inst_subst1 h b]

theorem solves_substEqs {σ : V → Tree} {v : V} {s : Term V} (h : σ v = s.inst σ) :
    ∀ {E : List (Eqn V)}, Solves σ E → Solves σ (substEqs v s E)
  | [], _ => by intro e he; simp [substEqs] at he
  | e :: E, hE => by
      rw [solves_cons] at hE
      simp only [substEqs]
      rw [solves_cons]
      refine ⟨?_, solves_substEqs h hE.2⟩
      show (subst1 v s e.1).inst σ = (subst1 v s e.2).inst σ
      rw [inst_subst1 h, inst_subst1 h]
      exact hE.1

theorem size_le_of_occurs {σ : V → Tree} {v : V} :
    ∀ {t : Term V}, t.occurs v = true → (σ v).size ≤ (t.inst σ).size
  | .var w, h => by
      simp only [Term.occurs, decide_eq_true_eq] at h
      subst h
      exact Nat.le_refl _
  | .node a b, h => by
      simp only [Term.occurs, Bool.or_eq_true] at h
      simp only [Term.inst, Tree.size]
      rcases h with h | h
      · have := size_le_of_occurs (σ := σ) h
        omega
      · have := size_le_of_occurs (σ := σ) h
        omega

theorem no_cycle {σ : V → Tree} {v : V} {a b : Term V} (h : (Term.node a b).occurs v = true) :
    σ v ≠ (Term.node a b).inst σ := by
  intro heq
  simp only [Term.occurs, Bool.or_eq_true] at h
  have hs : (σ v).size = ((Term.node a b).inst σ).size := congrArg Tree.size heq
  simp only [Term.inst, Tree.size] at hs
  rcases h with h | h
  · have := size_le_of_occurs (σ := σ) h
    omega
  · have := size_le_of_occurs (σ := σ) h
    omega

theorem clash_sound : ∀ (n : Nat) (E : List (Eqn V)), clash n E = true → ∀ σ, ¬ Solves σ E
  | 0, _, h, _, _ => by simp [clash] at h
  | n + 1, [], h, _, _ => by simp [clash] at h
  | n + 1, (.node a b, .node c d) :: E, h, σ, hs => by
      simp only [clash] at h
      apply clash_sound n _ h σ
      rw [solves_cons] at hs
      obtain ⟨h0, hE⟩ := hs
      have h0' : Tree.node (a.inst σ) (b.inst σ) = Tree.node (c.inst σ) (d.inst σ) := h0
      simp only [Tree.node.injEq] at h0'
      rw [solves_cons, solves_cons]
      exact ⟨h0'.1, h0'.2, hE⟩
  | n + 1, (.var v, .var w) :: E, h, σ, hs => by
      simp only [clash] at h
      rw [solves_cons] at hs
      obtain ⟨h0, hE⟩ := hs
      split at h
      · exact clash_sound n E h σ hE
      · exact clash_sound n _ h σ (solves_substEqs h0 hE)
  | n + 1, (.var v, .node a b) :: E, h, σ, hs => by
      simp only [clash] at h
      rw [solves_cons] at hs
      obtain ⟨h0, hE⟩ := hs
      split at h
      · next hocc => exact no_cycle hocc h0
      · exact clash_sound n _ h σ (solves_substEqs h0 hE)
  | n + 1, (.node a b, .var v) :: E, h, σ, hs => by
      simp only [clash] at h
      rw [solves_cons] at hs
      obtain ⟨h0, hE⟩ := hs
      split at h
      · next hocc => exact no_cycle hocc h0.symm
      · exact clash_sound n _ h σ (solves_substEqs h0.symm hE)

end Unif

/-! ## Clause programs and their least-fixed-point model -/

structure Clause where
  prem : List (Term Nat × Term Nat × Term Nat)
  head : Term Nat × Term Nat × Term Nat
  deriving DecidableEq

abbrev Program := List Clause

mutual
/-- `S P a b o`: `o` is a value of `a ◇ b`: the free pair, or an exceptional output. -/
inductive S (P : Program) : Tree → Tree → Tree → Prop where
  | free (a b : Tree) : S P a b (.node a b)
  | exc {a b o : Tree} : C P a b o → S P a b o
/-- `C P a b o`: some clause instance with satisfied premises gives `a ◇ b = o`. -/
inductive C (P : Program) : Tree → Tree → Tree → Prop where
  | fire (c : Clause) (θ : Nat → Tree) : c ∈ P →
      (∀ pr ∈ c.prem, S P (pr.1.inst θ) (pr.2.1.inst θ) (pr.2.2.inst θ)) →
      C P (c.head.1.inst θ) (c.head.2.1.inst θ) (c.head.2.2.inst θ)
end

theorem C_inv {P : Program} {a b o : Tree} (h : C P a b o) : ∃ c ∈ P, ∃ θ : Nat → Tree,
    c.head.1.inst θ = a ∧ c.head.2.1.inst θ = b ∧ c.head.2.2.inst θ = o ∧
    ∀ pr ∈ c.prem, S P (pr.1.inst θ) (pr.2.1.inst θ) (pr.2.2.inst θ) := by
  cases h with
  | fire c θ hc hp => exact ⟨c, hc, θ, rfl, rfl, rfl, hp⟩

open Classical in
/-- The magma operation of the clause model. -/
noncomputable def op (P : Program) (a b : Tree) : Tree :=
  if h : ∃ o, C P a b o then Classical.choose h else .node a b

theorem op_S (P : Program) (a b : Tree) : S P a b (op P a b) := by
  unfold op
  split
  · next h => exact S.exc (Classical.choose_spec h)
  · exact S.free a b

theorem op_free {P : Program} {a b : Tree} (h : ¬ ∃ o, C P a b o) : op P a b = .node a b := by
  unfold op
  split
  · next h' => exact absurd h' h
  · rfl

def Functional (P : Program) : Prop := ∀ a b o o', C P a b o → C P a b o' → o = o'

theorem op_fire {P : Program} {a b o : Tree} (hF : Functional P) (h : C P a b o) : op P a b = o := by
  unfold op
  split
  · next h' => exact hF a b _ o (Classical.choose_spec h') h
  · next h' => exact absurd ⟨o, h⟩ h'

/-! ## Functionality -/

def outDet (c : Clause) : Bool :=
  c.head.2.2.allV (fun v => c.head.1.occurs v || c.head.2.1.occurs v)

def headsClash (fuel : Nat) (c c' : Clause) : Bool :=
  clash fuel [(c.head.1.map Sum.inl, c'.head.1.map Sum.inr),
              (c.head.2.1.map Sum.inl, c'.head.2.1.map Sum.inr)]

def funcCheck (fuel : Nat) (P : Program) : Bool :=
  P.all outDet && P.all (fun c => P.all (fun c' => decide (c = c') || headsClash fuel c c'))

theorem funcCheck_sound {fuel : Nat} {P : Program} (h : funcCheck fuel P = true) : Functional P := by
  simp only [funcCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hdet, hpair⟩ := h
  intro a b o o' h1 h2
  obtain ⟨c, hc, θ, ha, hb, ho, -⟩ := C_inv h1
  obtain ⟨c', hc', θ', ha', hb', ho', -⟩ := C_inv h2
  have hp := hpair c hc c' hc'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with rfl | hcl
  · rw [← ho, ← ho']
    apply Term.inst_congr
    intro v hv
    have hd := Term.allV_occurs (hdet c hc) v hv
    simp only [Bool.or_eq_true] at hd
    rcases hd with hd | hd
    · exact Term.inst_agree _ (ha.trans ha'.symm) v hd
    · exact Term.inst_agree _ (hb.trans hb'.symm) v hd
  · exfalso
    apply clash_sound fuel _ hcl (Sum.elim θ θ')
    rw [solves_cons, solves_cons]
    refine ⟨?_, ?_, fun e he => by simp at he⟩
    · show (c.head.1.map Sum.inl).inst (Sum.elim θ θ') = (c'.head.1.map Sum.inr).inst (Sum.elim θ θ')
      rw [Term.inst_map, Term.inst_map]
      exact ha.trans ha'.symm
    · show (c.head.2.1.map Sum.inl).inst (Sum.elim θ θ') = (c'.head.2.1.map Sum.inr).inst (Sum.elim θ θ')
      rw [Term.inst_map, Term.inst_map]
      exact hb.trans hb'.symm

/-! ## Symbolic atoms and their meaning -/

/-- Unification atoms: law variables; the value of a law subterm; a variable of the copy of clause `j`
used at law subterm `u`; a variable of the `k`-th fresh clause copy of the premise reasoning. -/
inductive UV where
  | law : Nat → UV
  | opq : Term Nat → UV
  | cl : Term Nat → Nat → Nat → UV
  | fr : Nat → Nat → UV
  deriving DecidableEq

def atomOf : Term Nat → Term UV
  | .var v => .var (.law v)
  | .node a b => .var (.opq (.node a b))

def copyIn (u : Term Nat) (j : Nat) (p : Term Nat) : Term UV := p.map (UV.cl u j)

/-- S-goals: triples `(p, q, h)` meaning `S P p q h`. -/
abbrev Goal := Term UV × Term UV × Term UV

def GoalsHold (P : Program) (σ : UV → Tree) (G : List Goal) : Prop :=
  ∀ g ∈ G, S P (g.1.inst σ) (g.2.1.inst σ) (g.2.2.inst σ)

theorem goalsHold_cons {P : Program} {σ : UV → Tree} {g : Goal} {G : List Goal} :
    GoalsHold P σ (g :: G) ↔ S P (g.1.inst σ) (g.2.1.inst σ) (g.2.2.inst σ) ∧ GoalsHold P σ G := by
  constructor
  · intro h
    exact ⟨h g List.mem_cons_self, fun g' hg' => h g' (List.mem_cons_of_mem g hg')⟩
  · rintro ⟨h1, h2⟩ g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact h1
    · exact h2 g' hg'

theorem goalsHold_append {P : Program} {σ : UV → Tree} {G H : List Goal} (h1 : GoalsHold P σ G)
    (h2 : GoalsHold P σ H) : GoalsHold P σ (G ++ H) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h1 g hg
  · exact h2 g hg

def premsCl (u : Term Nat) (j : Nat) (c : Clause) : List Goal :=
  c.prem.map (fun pr => (copyIn u j pr.1, copyIn u j pr.2.1, copyIn u j pr.2.2))

theorem S_cases {P : Program} {a b o : Tree} (h : S P a b o) : o = .node a b ∨ C P a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc h => exact Or.inr h

/-- Clause `j` of `P` fires on inputs `(a, b)` with instance `θ`. -/
def FiresJ (P : Program) (j : Nat) (a b : Tree) (θ : Nat → Tree) : Prop :=
  ∃ c, nth P j = some c ∧ c.head.1.inst θ = a ∧ c.head.2.1.inst θ = b ∧
    ∀ pr ∈ c.prem, S P (pr.1.inst θ) (pr.2.1.inst θ) (pr.2.2.inst θ)

open Classical in
/-- The meaning of the atoms under a law assignment `ρ` (fresh copies are given meaning by `upd`). -/
noncomputable def sigStar (P : Program) (ρ : Nat → Tree) : UV → Tree
  | .law v => ρ v
  | .opq u => u.eval (op P) ρ
  | .cl (.node u0 u1) j v =>
      if h : ∃ θ, FiresJ P j (u0.eval (op P) ρ) (u1.eval (op P) ρ) θ then Classical.choose h v
      else .atom 0
  | .cl (.var _) _ _ => .atom 0
  | .fr _ _ => .atom 0

theorem sigStar_atomOf (P : Program) (ρ : Nat → Tree) :
    ∀ u : Term Nat, (atomOf u).inst (sigStar P ρ) = u.eval (op P) ρ
  | .var _ => rfl
  | .node _ _ => rfl

theorem sigStar_cl {P : Program} {ρ : Nat → Tree} {u0 u1 : Term Nat} {j : Nat}
    (h : ∃ θ, FiresJ P j (u0.eval (op P) ρ) (u1.eval (op P) ρ) θ) (v : Nat) :
    sigStar P ρ (.cl (.node u0 u1) j v) = Classical.choose h v := by
  simp only [sigStar, dite_eq_left h]

theorem copyIn_inst {P : Program} {ρ : Nat → Tree} {u0 u1 : Term Nat} {j : Nat}
    (h : ∃ θ, FiresJ P j (u0.eval (op P) ρ) (u1.eval (op P) ρ) θ) (p : Term Nat) :
    (copyIn (.node u0 u1) j p).inst (sigStar P ρ) = p.inst (Classical.choose h) := by
  unfold copyIn
  rw [Term.inst_map]
  congr 1
  funext v
  exact sigStar_cl h v

def fireEqs (u0 u1 : Term Nat) (j : Nat) (c : Clause) : List (Eqn UV) :=
  [(atomOf u0, copyIn (.node u0 u1) j c.head.1), (atomOf u1, copyIn (.node u0 u1) j c.head.2.1)]

/-- If clause `j` fires at the actual inputs of `u = u0*u1`, the atoms satisfy its firing equations, its
premises hold, and the copy's output is an output of `C`. -/
theorem sigStar_fire {P : Program} {ρ : Nat → Tree} {u0 u1 : Term Nat} {j : Nat} {θ : Nat → Tree}
    (hf : FiresJ P j (u0.eval (op P) ρ) (u1.eval (op P) ρ) θ) :
    ∃ c, nth P j = some c ∧ Solves (sigStar P ρ) (fireEqs u0 u1 j c) ∧
      GoalsHold P (sigStar P ρ) (premsCl (.node u0 u1) j c) ∧
      C P (u0.eval (op P) ρ) (u1.eval (op P) ρ) ((copyIn (.node u0 u1) j c.head.2.2).inst (sigStar P ρ)) := by
  have h : ∃ θ, FiresJ P j (u0.eval (op P) ρ) (u1.eval (op P) ρ) θ := ⟨θ, hf⟩
  obtain ⟨c, hc, ha, hb, hp⟩ := Classical.choose_spec h
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · unfold fireEqs
    rw [solves_cons, solves_cons]
    refine ⟨?_, ?_, fun e he => by simp at he⟩
    · show (atomOf u0).inst (sigStar P ρ) = (copyIn (.node u0 u1) j c.head.1).inst (sigStar P ρ)
      rw [sigStar_atomOf, copyIn_inst h, ha]
    · show (atomOf u1).inst (sigStar P ρ) = (copyIn (.node u0 u1) j c.head.2.1).inst (sigStar P ρ)
      rw [sigStar_atomOf, copyIn_inst h, hb]
  · intro g hg
    simp only [premsCl, List.mem_map] at hg
    obtain ⟨pr, hpr, rfl⟩ := hg
    show S P ((copyIn (.node u0 u1) j pr.1).inst (sigStar P ρ)) ((copyIn (.node u0 u1) j pr.2.1).inst (sigStar P ρ))
      ((copyIn (.node u0 u1) j pr.2.2).inst (sigStar P ρ))
    rw [copyIn_inst h, copyIn_inst h, copyIn_inst h]
    exact hp pr hpr
  · rw [copyIn_inst h]
    have hC := C.fire (P := P) c (Classical.choose h) (nth_mem hc) hp
    rw [ha, hb] at hC
    exact hC

/-! ## Premise reasoning (a verified `_possible` without back-links) -/

def frCopy (k : Nat) (p : Term Nat) : Term UV := p.map (UV.fr k)

def notFr (k : Nat) : UV → Bool
  | .law _ => true
  | .opq _ => true
  | .cl _ _ _ => true
  | .fr k' _ => !(k' == k)

def noFr (k : Nat) : Term UV → Bool
  | .var a => notFr k a
  | .node a b => noFr k a && noFr k b

def freshB (k : Nat) (G : List Goal) (E : List (Eqn UV)) : Bool :=
  G.all (fun g => noFr k g.1 && noFr k g.2.1 && noFr k g.2.2) && E.all (fun e => noFr k e.1 && noFr k e.2)

/-- The assignment `σ` with the `k`-th fresh copy set to `θ`. -/
def upd (σ : UV → Tree) (k : Nat) (θ : Nat → Tree) : UV → Tree
  | .law v => σ (.law v)
  | .opq u => σ (.opq u)
  | .cl u j v => σ (.cl u j v)
  | .fr k' v => if k' = k then θ v else σ (.fr k' v)

theorem upd_noFr {σ : UV → Tree} {k : Nat} {θ : Nat → Tree} :
    ∀ t : Term UV, noFr k t = true → t.inst (upd σ k θ) = t.inst σ
  | .var (.law _), _ => rfl
  | .var (.opq _), _ => rfl
  | .var (.cl _ _ _), _ => rfl
  | .var (.fr k' v), h => by
      have hk : k' ≠ k := by
        intro hk
        subst hk
        simp [noFr, notFr] at h
      show (if k' = k then θ v else σ (.fr k' v)) = σ (.fr k' v)
      simp [hk]
  | .node a b, h => by
      simp only [noFr, Bool.and_eq_true] at h
      simp only [Term.inst]
      rw [upd_noFr a h.1, upd_noFr b h.2]

theorem frCopy_inst (σ : UV → Tree) (k : Nat) (θ : Nat → Tree) (p : Term Nat) :
    (frCopy k p).inst (upd σ k θ) = p.inst θ := by
  unfold frCopy
  rw [Term.inst_map]
  congr 1
  funext v
  show (if k = k then θ v else σ (.fr k v)) = θ v
  simp

theorem fresh_solves {σ : UV → Tree} {k : Nat} {θ : Nat → Tree} {E : List (Eqn UV)}
    (h : E.all (fun e => noFr k e.1 && noFr k e.2) = true) (hs : Solves σ E) : Solves (upd σ k θ) E := by
  intro e he
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true] at h1
  rw [upd_noFr _ h1.1, upd_noFr _ h1.2]
  exact hs e he

theorem fresh_goals {P : Program} {σ : UV → Tree} {k : Nat} {θ : Nat → Tree} {G : List Goal}
    (h : G.all (fun g => noFr k g.1 && noFr k g.2.1 && noFr k g.2.2) = true) (hG : GoalsHold P σ G) :
    GoalsHold P (upd σ k θ) G := by
  intro g hg
  have h1 := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true] at h1
  rw [upd_noFr _ h1.1.1, upd_noFr _ h1.1.2, upd_noFr _ h1.2]
  exact hG g hg

def premsFr (k : Nat) (c : Clause) : List Goal :=
  c.prem.map (fun pr => (frCopy k pr.1, frCopy k pr.2.1, frCopy k pr.2.2))

def eqsFr (k : Nat) (g : Goal) (c : Clause) : List (Eqn UV) :=
  [(g.1, frCopy k c.head.1), (g.2.1, frCopy k c.head.2.1), (g.2.2, frCopy k c.head.2.2)]

/-- `imp fuel P n d k G E = true`: no assignment solves `E` and makes every S-goal of `G` true.  Each goal
`S p q h` is raw (`h = <p,q>`) or fired by a clause (a fresh copy `k`, whose own premises are expanded while
the depth `d` lasts and dropped afterwards, an over-approximation).  `n` bounds the recursion. -/
def imp (fuel : Nat) (P : Program) : Nat → Nat → Nat → List Goal → List (Eqn UV) → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, _, [], E => clash fuel E
  | n + 1, d, k, g :: G, E =>
    (clash fuel ((g.2.2, .node g.1 g.2.1) :: E) || imp fuel P n d k G ((g.2.2, .node g.1 g.2.1) :: E)) &&
      freshB k (g :: G) E &&
      P.all (fun c => clash fuel (eqsFr k g c ++ E) ||
        imp fuel P n (d - 1) (k + 1) ((if d = 0 then [] else premsFr k c) ++ G) (eqsFr k g c ++ E))

theorem imp_sound {fuel : Nat} {P : Program} :
    ∀ (n d k : Nat) (G : List Goal) (E : List (Eqn UV)), imp fuel P n d k G E = true →
      ∀ σ, Solves σ E → GoalsHold P σ G → False
  | 0, _, _, _, _, h, _, _, _ => by simp [imp] at h
  | n + 1, d, k, [], E, h, σ, hE, _ => by
      simp only [imp] at h
      exact clash_sound fuel E h σ hE
  | n + 1, d, k, g :: G, E, h, σ, hE, hG => by
      simp only [imp, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hraw, hfresh⟩, hfire⟩ := h
      rw [goalsHold_cons] at hG
      obtain ⟨hg, hGt⟩ := hG
      rcases S_cases hg with hfree | hC
      · have hE1 : Solves σ ((g.2.2, .node g.1 g.2.1) :: E) := by
          rw [solves_cons]
          exact ⟨hfree, hE⟩
        rcases hraw with h1 | h1
        · exact clash_sound fuel _ h1 σ hE1
        · exact imp_sound n d k G _ h1 σ hE1 hGt
      · obtain ⟨c, hc, θ, ha, hb, ho, hp⟩ := C_inv hC
        simp only [freshB, Bool.and_eq_true] at hfresh
        obtain ⟨hfG, hfE⟩ := hfresh
        have hfg := List.all_eq_true.mp hfG g List.mem_cons_self
        simp only [Bool.and_eq_true] at hfg
        have hfGt : G.all (fun g => noFr k g.1 && noFr k g.2.1 && noFr k g.2.2) = true :=
          List.all_eq_true.mpr (fun g' hg' => List.all_eq_true.mp hfG g' (List.mem_cons_of_mem g hg'))
        have hE2 : Solves (upd σ k θ) (eqsFr k g c ++ E) := by
          refine solves_append ?_ (fresh_solves hfE hE)
          unfold eqsFr
          rw [solves_cons, solves_cons, solves_cons]
          refine ⟨?_, ?_, ?_, fun e he => by simp at he⟩
          · show g.1.inst (upd σ k θ) = (frCopy k c.head.1).inst (upd σ k θ)
            rw [upd_noFr _ hfg.1.1, frCopy_inst, ha]
          · show g.2.1.inst (upd σ k θ) = (frCopy k c.head.2.1).inst (upd σ k θ)
            rw [upd_noFr _ hfg.1.2, frCopy_inst, hb]
          · show g.2.2.inst (upd σ k θ) = (frCopy k c.head.2.2).inst (upd σ k θ)
            rw [upd_noFr _ hfg.2, frCopy_inst, ho]
        have hG2 : GoalsHold P (upd σ k θ) ((if d = 0 then [] else premsFr k c) ++ G) := by
          refine goalsHold_append ?_ (fresh_goals hfGt hGt)
          split
          · intro g' hg'
            simp at hg'
          · intro g' hg'
            simp only [premsFr, List.mem_map] at hg'
            obtain ⟨pr, hpr, rfl⟩ := hg'
            show S P ((frCopy k pr.1).inst (upd σ k θ)) ((frCopy k pr.2.1).inst (upd σ k θ))
              ((frCopy k pr.2.2).inst (upd σ k θ))
            rw [frCopy_inst, frCopy_inst, frCopy_inst]
            exact hp pr hpr
        have hcf := List.all_eq_true.mp hfire c hc
        simp only [Bool.or_eq_true] at hcf
        rcases hcf with h1 | h1
        · exact clash_sound fuel _ h1 _ hE2
        · exact imp_sound n (d - 1) (k + 1) _ _ h1 _ hE2 hG2

/-! ## The walk over the inner nodes -/

structure NI where
  free : Bool
  u0 : Term Nat
  u1 : Term Nat

/-- Settings of the criterion: `br` case splits at opaque nodes; `prem` premise reasoning with depth `depth`
and recursion bound `steps`; `carry` keeps the premises of assumed firings as joint obligations. -/
structure Cfg where
  br : Bool
  prem : Bool
  depth : Nat
  steps : Nat
  carry : Bool

def NoFire (P : Program) (a b : Tree) : Prop := ¬ ∃ o, C P a b o

def closedB (fuel : Nat) (P : Program) (cfg : Cfg) (E : List (Eqn UV)) (G : List Goal) : Bool :=
  clash fuel E || (cfg.prem && imp fuel P cfg.steps cfg.depth 0 G E)

theorem closedB_sound {fuel : Nat} {P : Program} {cfg : Cfg} {E : List (Eqn UV)} {G : List Goal}
    (h : closedB fuel P cfg E G = true) (σ : UV → Tree) (hE : Solves σ E) (hG : GoalsHold P σ G) : False := by
  simp only [closedB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact clash_sound fuel E h σ hE
  · exact imp_sound _ _ _ _ _ h σ hE hG

theorem closedB_false {fuel : Nat} {P : Program} {cfg : Cfg} {E : List (Eqn UV)} {G : List Goal}
    {σ : UV → Tree} (hE : Solves σ E) (hG : GoalsHold P σ G) : closedB fuel P cfg E G = false := by
  cases h : closedB fuel P cfg E G
  · rfl
  · exact (closedB_sound h σ hE hG).elim

def feq (n : NI) : Eqn UV := (atomOf (.node n.u0 n.u1), .node (atomOf n.u0) (atomOf n.u1))

def exEqs (n : NI) (j : Nat) (c : Clause) : List (Eqn UV) :=
  (atomOf (.node n.u0 n.u1), copyIn (.node n.u0 n.u1) j c.head.2.2) :: fireEqs n.u0 n.u1 j c

def explore (fuel : Nat) (cfg : Cfg) (P : Program) : List NI → List (Eqn UV) → List Goal → Bool
  | [], _, _ => true
  | n :: L, E, O =>
    if n.free then
      allIdx (fun j c => closedB fuel P cfg (fireEqs n.u0 n.u1 j c ++ E)
          (premsCl (.node n.u0 n.u1) j c ++ O)) 0 P &&
        explore fuel cfg P L (feq n :: E) O
    else if cfg.br then
      (closedB fuel P cfg (feq n :: E) O || explore fuel cfg P L (feq n :: E) O) &&
        allIdx (fun j c =>
          closedB fuel P cfg (exEqs n j c ++ E) (premsCl (.node n.u0 n.u1) j c ++ O) ||
            explore fuel cfg P L (exEqs n j c ++ E)
              (if cfg.carry then premsCl (.node n.u0 n.u1) j c ++ O else O)) 0 P
    else explore fuel cfg P L E O

theorem explore_sound {fuel : Nat} {cfg : Cfg} {P : Program} {ρ : Nat → Tree} (hF : Functional P) :
    ∀ (L : List NI) (E : List (Eqn UV)) (O : List Goal), explore fuel cfg P L E O = true →
      Solves (sigStar P ρ) E → GoalsHold P (sigStar P ρ) O →
      ∀ n ∈ L, n.free = true → NoFire P (n.u0.eval (op P) ρ) (n.u1.eval (op P) ρ)
  | [], _, _, _, _, _ => by intro n hn; simp at hn
  | n :: L, E, O, h, hE, hO => by
    have hnf : n.free = true → NoFire P (n.u0.eval (op P) ρ) (n.u1.eval (op P) ρ) := by
      intro hfree ⟨o, hC⟩
      simp only [explore, hfree, ite_true, Bool.and_eq_true] at h
      obtain ⟨c, hcP, θ, ha, hb, -, hp⟩ := C_inv hC
      obtain ⟨j, hj⟩ := mem_nth hcP
      obtain ⟨c', hj', hsol, hprem, -⟩ := sigStar_fire (u0 := n.u0) (u1 := n.u1) ⟨c, hj, ha, hb, hp⟩
      rw [hj] at hj'
      cases hj'
      have hcl := allIdx_sound h.1 j c hj
      simp only [Nat.zero_add] at hcl
      exact closedB_sound hcl (sigStar P ρ) (solves_append hsol hE) (goalsHold_append hprem hO)
    have hfe : NoFire P (n.u0.eval (op P) ρ) (n.u1.eval (op P) ρ) →
        Solves (sigStar P ρ) (feq n :: E) := by
      intro hno
      rw [solves_cons]
      refine ⟨?_, hE⟩
      show (atomOf (.node n.u0 n.u1)).inst (sigStar P ρ) =
        Tree.node ((atomOf n.u0).inst (sigStar P ρ)) ((atomOf n.u1).inst (sigStar P ρ))
      rw [sigStar_atomOf, sigStar_atomOf, sigStar_atomOf]
      exact op_free hno
    have hrest : ∀ n' ∈ L, n'.free = true → NoFire P (n'.u0.eval (op P) ρ) (n'.u1.eval (op P) ρ) := by
      by_cases hfree : n.free = true
      · have h' := h
        simp only [explore, hfree, ite_true, Bool.and_eq_true] at h'
        exact explore_sound hF L _ O h'.2 (hfe (hnf hfree)) hO
      · have hfree' : n.free = false := by simpa using hfree
        by_cases hbr : cfg.br = true
        · have h' := h
          simp only [explore, hfree', hbr, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true,
            Bool.or_eq_true] at h'
          by_cases hfire : ∃ o, C P (n.u0.eval (op P) ρ) (n.u1.eval (op P) ρ) o
          · obtain ⟨o, hC⟩ := hfire
            obtain ⟨c, hcP, θ, ha, hb, -, hp⟩ := C_inv hC
            obtain ⟨j, hj⟩ := mem_nth hcP
            obtain ⟨c', hj', hsol, hprem, hCo⟩ :=
              sigStar_fire (u0 := n.u0) (u1 := n.u1) ⟨c, hj, ha, hb, hp⟩
            rw [hj] at hj'
            cases hj'
            have hE' : Solves (sigStar P ρ) (exEqs n j c ++ E) := by
              unfold exEqs
              rw [List.cons_append, solves_cons]
              refine ⟨?_, solves_append hsol hE⟩
              show (atomOf (.node n.u0 n.u1)).inst (sigStar P ρ) = _
              rw [sigStar_atomOf]
              exact op_fire hF hCo
            have hO' : GoalsHold P (sigStar P ρ) (premsCl (.node n.u0 n.u1) j c ++ O) :=
              goalsHold_append hprem hO
            have hb2 := allIdx_sound h'.2 j c hj
            simp only [Nat.zero_add, Bool.or_eq_true] at hb2
            rcases hb2 with hb2 | hb2
            · exact (closedB_sound hb2 _ hE' hO').elim
            · refine explore_sound hF L _ _ hb2 hE' ?_
              split
              · exact hO'
              · exact hO
          · have hs := hfe hfire
            rcases h'.1 with h1 | h1
            · exact (closedB_sound h1 _ hs hO).elim
            · exact explore_sound hF L _ O h1 hs hO
        · have hbr' : cfg.br = false := by simpa using hbr
          have h' := h
          simp only [explore, hfree', hbr', Bool.false_eq_true, ite_false] at h'
          exact explore_sound hF L E O h' hE hO
    intro n' hn' hfree'
    rcases List.mem_cons.mp hn' with rfl | hn'
    · exact hnf hfree'
    · exact hrest n' hn' hfree'

/-! ## Marked law terms -/

inductive MTm where
  | var : Nat → MTm
  | free : MTm → MTm → MTm
  | opq : MTm → MTm → MTm

namespace MTm

def erase : MTm → Term Nat
  | var v => .var v
  | free a b => .node a.erase b.erase
  | opq a b => .node a.erase b.erase

/-- Symbolic value: law variables, free pairs, opaque atoms. -/
def sym : MTm → Term UV
  | var v => .var (.law v)
  | free a b => .node a.sym b.sym
  | opq a b => .var (.opq (.node a.erase b.erase))

/-- Inner nodes in post-order. -/
def flatten : MTm → List NI
  | var _ => []
  | free a b => a.flatten ++ b.flatten ++ [⟨true, a.erase, b.erase⟩]
  | opq a b => a.flatten ++ b.flatten ++ [⟨false, a.erase, b.erase⟩]

abbrev Fact := Term UV × Term UV × Term UV

/-- Facts `S(sym a, sym b, atom)` of the opaque nodes. -/
def facts : MTm → List Fact
  | var _ => []
  | free a b => a.facts ++ b.facts
  | opq a b => (a.sym, b.sym, .var (.opq (.node a.erase b.erase))) :: (a.facts ++ b.facts)

def AllFree (P : Program) (ρ : Nat → Tree) (m : MTm) : Prop :=
  ∀ n ∈ m.flatten, n.free = true → NoFire P (n.u0.eval (op P) ρ) (n.u1.eval (op P) ρ)

theorem allFree_l {P ρ} {a b : MTm} (h : AllFree P ρ (free a b)) : AllFree P ρ a :=
  fun n hn => h n (by simp [flatten, hn])
theorem allFree_r {P ρ} {a b : MTm} (h : AllFree P ρ (free a b)) : AllFree P ρ b :=
  fun n hn => h n (by simp [flatten, hn])
theorem allFree_ol {P ρ} {a b : MTm} (h : AllFree P ρ (opq a b)) : AllFree P ρ a :=
  fun n hn => h n (by simp [flatten, hn])
theorem allFree_or {P ρ} {a b : MTm} (h : AllFree P ρ (opq a b)) : AllFree P ρ b :=
  fun n hn => h n (by simp [flatten, hn])

/-- The symbolic value is the actual value once no free node fires. -/
theorem good {P : Program} {ρ : Nat → Tree} :
    ∀ m : MTm, AllFree P ρ m → m.sym.inst (sigStar P ρ) = m.erase.eval (op P) ρ
  | var _, _ => rfl
  | opq _ _, _ => rfl
  | free a b, h => by
      have ha := good a (allFree_l h)
      have hb := good b (allFree_r h)
      have hn : NoFire P (a.erase.eval (op P) ρ) (b.erase.eval (op P) ρ) :=
        h ⟨true, a.erase, b.erase⟩ (by simp [flatten]) rfl
      show Tree.node (a.sym.inst (sigStar P ρ)) (b.sym.inst (sigStar P ρ)) =
        op P (a.erase.eval (op P) ρ) (b.erase.eval (op P) ρ)
      rw [ha, hb, op_free hn]

theorem facts_sound {P : Program} {ρ : Nat → Tree} :
    ∀ m : MTm, AllFree P ρ m → ∀ f ∈ m.facts,
      S P (f.1.inst (sigStar P ρ)) (f.2.1.inst (sigStar P ρ)) (f.2.2.inst (sigStar P ρ))
  | var _, _, f, hf => by simp [facts] at hf
  | free a b, h, f, hf => by
      simp only [facts, List.mem_append] at hf
      rcases hf with hf | hf
      · exact facts_sound a (allFree_l h) f hf
      · exact facts_sound b (allFree_r h) f hf
  | opq a b, h, f, hf => by
      simp only [facts, List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | hf | hf
      · show S P (a.sym.inst (sigStar P ρ)) (b.sym.inst (sigStar P ρ))
          (op P (a.erase.eval (op P) ρ) (b.erase.eval (op P) ρ))
        rw [good a (allFree_ol h), good b (allFree_or h)]
        exact op_S P _ _
      · exact facts_sound a (allFree_ol h) f hf
      · exact facts_sound b (allFree_or h) f hf

end MTm

/-! ## The root and the criterion -/

def tauOf (τ : List (Term UV)) (v : Nat) : Term UV := (nth τ v).getD (.var (.law 0))

def premOK (F : List MTm.Fact) (f : MTm.Fact) : Bool :=
  decide (f.2.2 = .node f.1 f.2.1) || F.any (fun g => decide (g = f))

def rootOK (P : Program) (x : Nat) (m0 m1 : MTm) (k : Nat) (τ : List (Term UV)) : Bool :=
  match nth P k with
  | none => false
  | some c =>
    decide (c.head.1.bind (tauOf τ) = m0.sym) && decide (c.head.2.1.bind (tauOf τ) = m1.sym) &&
      decide (c.head.2.2.bind (tauOf τ) = .var (.law x)) &&
      c.prem.all (fun pr => premOK (m0.facts ++ m1.facts)
        (pr.1.bind (tauOf τ), pr.2.1.bind (tauOf τ), pr.2.2.bind (tauOf τ)))

/-- The criterion.  NO-OVERLAP is `cfg = ⟨false, false, 0, 0, false⟩`. -/
def check (fuel : Nat) (cfg : Cfg) (P : Program) (x : Nat) (t : Term Nat) (m0 m1 : MTm) (k : Nat)
    (τ : List (Term UV)) : Bool :=
  decide (t = .node m0.erase m1.erase) && funcCheck fuel P &&
    explore fuel cfg P (m0.flatten ++ m1.flatten) [] [] && rootOK P x m0 m1 k τ

theorem check_sound {fuel : Nat} {cfg : Cfg} {P : Program} {x : Nat} {t : Term Nat} {m0 m1 : MTm}
    {k : Nat} {τ : List (Term UV)} (h : check fuel cfg P x t m0 m1 k τ = true) :
    ∀ ρ : Nat → Tree, t.eval (op P) ρ = ρ x := by
  intro ρ
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, hfc⟩, hex⟩, hroot⟩ := h
  have hF := funcCheck_sound hfc
  have hnf := explore_sound (ρ := ρ) hF _ [] [] hex (fun e he => by simp at he) (fun g hg => by simp at hg)
  have h0 : MTm.AllFree P ρ m0 := fun n hn => hnf n (List.mem_append_left _ hn)
  have h1 : MTm.AllFree P ρ m1 := fun n hn => hnf n (List.mem_append_right _ hn)
  have g0 := MTm.good m0 h0
  have g1 := MTm.good m1 h1
  subst ht
  show op P (m0.erase.eval (op P) ρ) (m1.erase.eval (op P) ρ) = ρ x
  rw [← g0, ← g1]
  unfold rootOK at hroot
  split at hroot
  · exact absurd hroot (by decide)
  · next c hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hroot
    obtain ⟨⟨⟨hh0, hh1⟩, hho⟩, hprem⟩ := hroot
    apply op_fire hF
    have e0 : c.head.1.inst (fun v => (tauOf τ v).inst (sigStar P ρ)) = m0.sym.inst (sigStar P ρ) := by
      rw [← hh0, Term.inst_bind]
    have e1 : c.head.2.1.inst (fun v => (tauOf τ v).inst (sigStar P ρ)) = m1.sym.inst (sigStar P ρ) := by
      rw [← hh1, Term.inst_bind]
    have eo : c.head.2.2.inst (fun v => (tauOf τ v).inst (sigStar P ρ)) = ρ x := by
      rw [← Term.inst_bind, hho]
      rfl
    rw [← e0, ← e1, ← eo]
    apply C.fire c _ (nth_mem hc)
    intro pr hpr
    have hp := hprem pr hpr
    simp only [premOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hp
    rw [← Term.inst_bind, ← Term.inst_bind, ← Term.inst_bind]
    rcases hp with hraw | ⟨f, hf, hfeq⟩
    · rw [hraw]
      exact S.free _ _
    · subst hfeq
      rcases List.mem_append.mp hf with hf | hf
      · exact MTm.facts_sound m0 h0 _ hf
      · exact MTm.facts_sound m1 h1 _ hf

/-- Packaged form used by the per-law files. -/
theorem law_holds {fuel : Nat} {cfg : Cfg} {P : Program} {x : Nat} {t : Term Nat} {m0 m1 : MTm}
    {k : Nat} {τ : List (Term UV)} (h : check fuel cfg P x t m0 m1 k τ = true) (ρ : Nat → Tree) :
    ρ x = t.eval (op P) ρ :=
  (check_sound h ρ).symm

theorem tree_nontrivial : Tree.atom 0 ≠ Tree.atom 1 := by decide

end ClauseReflect

#print axioms ClauseReflect.check_sound
#print axioms ClauseReflect.law_holds

/-!
# ClauseReflect: kernel-checked clause models by reflection (version 2, certificate-guided)

Swarm role B2, 2026-11-20 (report: lab/research/swarm_20261120/B2.md).  Core Lean 4 only (no Mathlib).
One soundness theorem (`check_sound`), proved once; each law is then certified by kernel evaluation of the
Boolean function `check` with `decide +kernel` (never `native_decide`).  The search for a refutation is done
outside (by `p8/clausereflect.py`); the kernel only replays the resulting instruction stream, so an
untrusted search can never produce a wrong certificate: a wrong stream makes `check` answer `false`.
(Version 1, which searched inside the kernel, is kept as `ClauseReflectV1_search_in_kernel.lean`.)

## Objects
* `Tree`: finite binary trees over `Nat` atoms (the carrier).
* `Term V`: patterns over variables `V` with one binary constructor `node`.
* A clause `S(p1,q1,h1) & ... => C(pL,pR,pO)`; a program `P` is a list of clauses.
* `S P`, `C P`: the least relations closed under
    `S a b (node a b)`,   `C a b o → S a b o`,
    and, for a clause of `P` and an instance `θ` whose premises hold under `S`, `C (pL θ) (pR θ) (pO θ)`.
* `op P a b`: an output `o` with `C P a b o` if one exists (unique when `P` is functional), else `node a b`.
  So `(Tree, op P)` is a magma, nontrivial since `atom 0 ≠ atom 1`.

## The criterion `check fuel steps P x t m0 m1 k τ I`
The law is `x = t`, `t = node t0 t1`; the marked terms `m0`, `m1` (erasing to `t0`, `t1`) say for each inner
node below the root whether it is `free` (must evaluate to its free pair) or `opq` (opaque).
1. `funcCheck`: each clause's head output variables occur in its head inputs, and the heads of two distinct
   clauses (renamed apart) do not unify.  Then `C P` is functional (`funcCheck_sound`).
2. `run`: a task machine driven by the instruction stream `I`.
   * `walk L E O`: walk the inner nodes `L` (post-order) under equations `E` and S-goals `O`.  Every law
     subterm `u` has an atom (`atomOf u`) meaning its actual value; `cl u j v` means the instance chosen when
     clause `j` fires at `u` (`sigStar`).  A free node spawns one refutation task per clause (its head copy
     equated with the node's inputs, its premises as goals) and continues with `atom u = <atom u0, atom u1>`.
     An opaque node is skipped (`nobr`) or split (`br flags`) into the free case and one case per clause;
     each case is refuted or walked on.
   * `ref k G E`: no assignment solves `E` with all goals `G`.  Closed by `clash` (Robinson unification
     with occurs check fails) or `split i keeps`: goal `i` (`S p q h`) is raw (`h = <p,q>`) or fired by some
     clause, whose fresh copy `k` is equated with `(p, q, h)`; its premises are added when `keeps` says so.
3. `rootOK`: clause `P[k]` under `τ` has head inputs equal to the symbolic values of `t0`, `t1`
   (`MTm.sym`: law variables, free pairs, opaque atoms) and output `x`; each premise is raw or the fact of an
   opaque node.
## Main theorem
`check_sound : check ... = true → ∀ ρ, t.eval (op P) ρ = ρ x`.
Clash soundness uses one direction of Robinson unification only (failure ⇒ no unifier).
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

/-- Boolean structural equality (cheap for the kernel). -/
def beq [BEq V] : Term V → Term V → Bool
  | var a, var b => a == b
  | node a b, node c d => beq a c && beq b d
  | _, _ => false

def occurs [BEq V] (v : V) : Term V → Bool
  | var w => v == w
  | node a b => occurs v a || occurs v b

def allV (p : V → Bool) : Term V → Bool
  | var v => p v
  | node a b => allV p a && allV p b

theorem eq_of_beq' [BEq V] [LawfulBEq V] : ∀ {s t : Term V}, beq s t = true → s = t
  | var a, var b, h => by
      simp only [beq, beq_iff_eq] at h
      rw [h]
  | node a b, node c d, h => by
      simp only [beq, Bool.and_eq_true] at h
      rw [eq_of_beq' h.1, eq_of_beq' h.2]
  | var _, node _ _, h => by simp [beq] at h
  | node _ _, var _, h => by simp [beq] at h

theorem beq_refl' [BEq V] [LawfulBEq V] : ∀ t : Term V, beq t t = true
  | var a => by simp [beq]
  | node a b => by simp [beq, beq_refl' a, beq_refl' b]

theorem inst_map (g : V → W) (σ : W → Tree) :
    ∀ t : Term V, (map g t).inst σ = t.inst (fun v => σ (g v))
  | var _ => rfl
  | node a b => by simp only [map, inst, inst_map g σ a, inst_map g σ b]

theorem inst_bind (τ : V → Term W) (σ : W → Tree) :
    ∀ t : Term V, (bind τ t).inst σ = t.inst (fun v => (τ v).inst σ)
  | var _ => rfl
  | node a b => by simp only [bind, inst, inst_bind τ σ a, inst_bind τ σ b]

theorem inst_congr [BEq V] [LawfulBEq V] {σ σ' : V → Tree} :
    ∀ t : Term V, (∀ v, t.occurs v = true → σ v = σ' v) → t.inst σ = t.inst σ'
  | var v, h => h v (by simp [occurs])
  | node a b, h => by
      simp only [inst]
      rw [inst_congr a (fun v hv => h v (by simp [occurs, hv])),
          inst_congr b (fun v hv => h v (by simp [occurs, hv]))]

theorem inst_agree [BEq V] [LawfulBEq V] {σ σ' : V → Tree} :
    ∀ t : Term V, t.inst σ = t.inst σ' → ∀ v, t.occurs v = true → σ v = σ' v
  | var w, h, v, hv => by
      simp only [occurs, beq_iff_eq] at hv
      subst hv
      exact h
  | node a b, h, v, hv => by
      simp only [inst, Tree.node.injEq] at h
      simp only [occurs, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · exact inst_agree a h.1 v hv
      · exact inst_agree b h.2 v hv

theorem allV_occurs [BEq V] [LawfulBEq V] {p : V → Bool} :
    ∀ {t : Term V}, t.allV p = true → ∀ v, t.occurs v = true → p v = true
  | var w, h, v, hv => by
      simp only [occurs, beq_iff_eq] at hv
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

def dropNth {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: l, 0 => l
  | a :: l, n + 1 => a :: dropNth l n

theorem mem_of_mem_dropNth {α : Type} : ∀ {l : List α} {n : Nat} {a : α}, a ∈ dropNth l n → a ∈ l
  | [], _, _, h => by simp [dropNth] at h
  | b :: l, 0, a, h => List.mem_cons_of_mem b h
  | b :: l, n + 1, a, h => by
      simp only [dropNth, List.mem_cons] at h
      rcases h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (mem_of_mem_dropNth h)

/-! ## Unification failure (one direction of Robinson's algorithm) -/

section Unif
variable {V : Type} [BEq V] [LawfulBEq V]

abbrev Eqn (V : Type) := Term V × Term V

def subst1 (v : V) (s : Term V) : Term V → Term V
  | .var w => if v == w then s else .var w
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
  | n + 1, (.var v, .var w) :: E => if v == w then clash n E else clash n (substEqs v (.var w) E)
  | n + 1, (.var v, .node a b) :: E =>
      if (Term.node a b).occurs v then true else clash n (substEqs v (.node a b) E)
  | n + 1, (.node a b, .var v) :: E =>
      if (Term.node a b).occurs v then true else clash n (substEqs v (.node a b) E)

def Solves (σ : V → Tree) (E : List (Eqn V)) : Prop := ∀ e ∈ E, e.1.inst σ = e.2.inst σ

omit [BEq V] [LawfulBEq V] in
theorem solves_cons {σ : V → Tree} {e : Eqn V} {E : List (Eqn V)} :
    Solves σ (e :: E) ↔ e.1.inst σ = e.2.inst σ ∧ Solves σ E := by
  constructor
  · intro h
    exact ⟨h e List.mem_cons_self, fun e' he' => h e' (List.mem_cons_of_mem e he')⟩
  · rintro ⟨h1, h2⟩ e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h1
    · exact h2 e' he'

omit [BEq V] [LawfulBEq V] in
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
          have : v = w := by simpa using hvw
          subst this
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
      simp only [Term.occurs, beq_iff_eq] at h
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

theorem S_cases {P : Program} {a b o : Tree} (h : S P a b o) : o = .node a b ∨ C P a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc h => exact Or.inr h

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

/-! ## Symbolic atoms -/

/-- Unification atoms: law variables; the value of a law subterm; a variable of the copy of clause `j`
used at law subterm `u`; a variable of the `k`-th fresh clause copy. -/
inductive UV where
  | law : Nat → UV
  | opq : Term Nat → UV
  | cl : Term Nat → Nat → Nat → UV
  | fr : Nat → Nat → UV

def UV.beq : UV → UV → Bool
  | .law a, .law b => a == b
  | .opq u, .opq u' => Term.beq u u'
  | .cl u j v, .cl u' j' v' => Term.beq u u' && j == j' && v == v'
  | .fr k v, .fr k' v' => k == k' && v == v'
  | _, _ => false

instance : BEq UV := ⟨UV.beq⟩

instance : LawfulBEq UV where
  eq_of_beq {a b} h := by
    change UV.beq a b = true at h
    cases a <;> cases b <;> simp only [UV.beq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    · rw [h]
    · rw [Term.eq_of_beq' h]
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [Term.eq_of_beq' h1, h2, h3]
    · rw [h.1, h.2]
  rfl {a} := by
    change UV.beq a a = true
    cases a <;> simp [UV.beq, Term.beq_refl']

/-! ## Functionality -/

def outDet (c : Clause) : Bool :=
  c.head.2.2.allV (fun v => c.head.1.occurs v || c.head.2.1.occurs v)

def headsClash (fuel : Nat) (c c' : Clause) : Bool :=
  clash fuel [(c.head.1.map (UV.fr 0), c'.head.1.map (UV.fr 1)),
              (c.head.2.1.map (UV.fr 0), c'.head.2.1.map (UV.fr 1))]

def funcCheck (fuel : Nat) (P : Program) : Bool :=
  P.all outDet && P.all (fun c => P.all (fun c' => decide (c = c') || headsClash fuel c c'))

/-- Assignment of the two renamed copies. -/
def twoSig (θ θ' : Nat → Tree) : UV → Tree
  | .fr 0 v => θ v
  | .fr (_ + 1) v => θ' v
  | _ => .atom 0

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
    apply clash_sound fuel _ hcl (twoSig θ θ')
    rw [solves_cons, solves_cons]
    refine ⟨?_, ?_, fun e he => by simp at he⟩
    · show (c.head.1.map (UV.fr 0)).inst (twoSig θ θ') = (c'.head.1.map (UV.fr 1)).inst (twoSig θ θ')
      rw [Term.inst_map, Term.inst_map]
      exact ha.trans ha'.symm
    · show (c.head.2.1.map (UV.fr 0)).inst (twoSig θ θ') = (c'.head.2.1.map (UV.fr 1)).inst (twoSig θ θ')
      rw [Term.inst_map, Term.inst_map]
      exact hb.trans hb'.symm

/-! ## Meaning of the atoms -/

def atomOf : Term Nat → Term UV
  | .var v => .var (.law v)
  | .node a b => .var (.opq (.node a b))

def copyIn (u : Term Nat) (j : Nat) (p : Term Nat) : Term UV := p.map (UV.cl u j)

/-- S-goals: triples `(p, q, h)` meaning `S P p q h`. -/
abbrev Goal := Term UV × Term UV × Term UV

def GoalsHold (P : Program) (σ : UV → Tree) (G : List Goal) : Prop :=
  ∀ g ∈ G, S P (g.1.inst σ) (g.2.1.inst σ) (g.2.2.inst σ)

theorem goalsHold_append {P : Program} {σ : UV → Tree} {G H : List Goal} (h1 : GoalsHold P σ G)
    (h2 : GoalsHold P σ H) : GoalsHold P σ (G ++ H) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h1 g hg
  · exact h2 g hg

def premsCl (u : Term Nat) (j : Nat) (c : Clause) : List Goal :=
  c.prem.map (fun pr => (copyIn u j pr.1, copyIn u j pr.2.1, copyIn u j pr.2.2))

/-- Clause `j` of `P` fires on inputs `(a, b)` with instance `θ`. -/
def FiresJ (P : Program) (j : Nat) (a b : Tree) (θ : Nat → Tree) : Prop :=
  ∃ c, nth P j = some c ∧ c.head.1.inst θ = a ∧ c.head.2.1.inst θ = b ∧
    ∀ pr ∈ c.prem, S P (pr.1.inst θ) (pr.2.1.inst θ) (pr.2.2.inst θ)

open Classical in
/-- The meaning of the atoms under a law assignment `ρ` (fresh copies get meaning through `upd`). -/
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

/-! ## Fresh copies -/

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

/-! ## The task machine -/

structure NI where
  free : Bool
  u0 : Term Nat
  u1 : Term Nat

def NoFire (P : Program) (a b : Tree) : Prop := ¬ ∃ o, C P a b o

def feq (n : NI) : Eqn UV := (atomOf (.node n.u0 n.u1), .node (atomOf n.u0) (atomOf n.u1))

def exEqs (n : NI) (j : Nat) (c : Clause) : List (Eqn UV) :=
  (atomOf (.node n.u0 n.u1), copyIn (.node n.u0 n.u1) j c.head.2.2) :: fireEqs n.u0 n.u1 j c

inductive Task where
  | walk : List NI → List (Eqn UV) → List Goal → Task
  | ref : Nat → List Goal → List (Eqn UV) → Task

inductive Ins where
  | nobr : Ins
  | br : List Bool → Ins
  | clash : Ins
  | split : Nat → List Bool → Ins
  | clashSub : List Nat → Ins

/-- The equations at the given positions (a sub-list: unsatisfiable picks refute the whole list). -/
def pick {α : Type} (E : List α) (ix : List Nat) : List α := ix.filterMap (nth E)

theorem mem_pick {α : Type} {E : List α} {ix : List Nat} {e : α} (h : e ∈ pick E ix) : e ∈ E := by
  simp only [pick, List.mem_filterMap] at h
  obtain ⟨i, -, hi⟩ := h
  exact nth_mem hi

/-- Refutation tasks of a free node: one per clause. -/
def freeTs (nd : NI) (E : List (Eqn UV)) (O : List Goal) : Nat → List Clause → List Task
  | _, [] => []
  | j, c :: cs => .ref 0 (premsCl (.node nd.u0 nd.u1) j c ++ O) (fireEqs nd.u0 nd.u1 j c ++ E) ::
      freeTs nd E O (j + 1) cs

/-- A case of an opaque node: refuted (`true`) or walked on (`false`). -/
def caseT (L : List NI) (E : List (Eqn UV)) (O : List Goal) : Bool → Task
  | true => .ref 0 O E
  | false => .walk L E O

def brCl (nd : NI) (L : List NI) (E : List (Eqn UV)) (O : List Goal) : Nat → List Clause → List Bool → List Task
  | j, c :: cs, f :: fs =>
      caseT L (exEqs nd j c ++ E) (premsCl (.node nd.u0 nd.u1) j c ++ O) f :: brCl nd L E O (j + 1) cs fs
  | _, _, _ => []

def brTs (P : Program) (nd : NI) (L : List NI) (E : List (Eqn UV)) (O : List Goal) : List Bool → List Task
  | [] => []
  | f :: fs => caseT L (feq nd :: E) O f :: brCl nd L E O 0 P fs

def splitTs (k : Nat) (g : Goal) (G : List Goal) (E : List (Eqn UV)) : List Clause → List Bool → List Task
  | c :: cs, kp :: ks =>
      .ref (k + 1) ((if kp then premsFr k c else []) ++ G) (eqsFr k g c ++ E) :: splitTs k g G E cs ks
  | _, _ => []

/-- The machine: processes the task list from the front, consuming instructions. -/
def run (fuel : Nat) (P : Program) : Nat → List Ins → List Task → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | n + 1, I, .walk [] _ _ :: T => run fuel P n I T
  | n + 1, I, .walk (nd :: L) E O :: T =>
      if nd.free then run fuel P n I (freeTs nd E O 0 P ++ .walk L (feq nd :: E) O :: T)
      else match I with
        | .nobr :: I' => run fuel P n I' (.walk L E O :: T)
        | .br fl :: I' => (fl.length == P.length + 1) && run fuel P n I' (brTs P nd L E O fl ++ T)
        | _ => false
  | n + 1, I, .ref k G E :: T =>
      match I with
      | .clash :: I' => clash fuel E && run fuel P n I' T
      | .clashSub ix :: I' => clash fuel (pick E ix) && run fuel P n I' T
      | .split i ks :: I' =>
        match nth G i with
        | none => false
        | some g => freshB k G E && (ks.length == P.length) &&
            run fuel P n I' (.ref k (dropNth G i) ((g.2.2, .node g.1 g.2.1) :: E) ::
              (splitTs k g (dropNth G i) E P ks ++ T))
      | _ => false

/-- What a task promises, under the law assignment `ρ`. -/
def Valid (P : Program) (ρ : Nat → Tree) : Task → Prop
  | .walk L E O => Solves (sigStar P ρ) E → GoalsHold P (sigStar P ρ) O →
      ∀ nd ∈ L, nd.free = true → NoFire P (nd.u0.eval (op P) ρ) (nd.u1.eval (op P) ρ)
  | .ref _ G E => ∀ σ, Solves σ E → GoalsHold P σ G → False

theorem mem_freeTs {nd : NI} {E : List (Eqn UV)} {O : List Goal} :
    ∀ {i : Nat} {cs : List Clause} {j : Nat} {c : Clause}, nth cs j = some c →
      Task.ref 0 (premsCl (.node nd.u0 nd.u1) (i + j) c ++ O) (fireEqs nd.u0 nd.u1 (i + j) c ++ E) ∈
        freeTs nd E O i cs
  | _, [], _, _, h => by simp [nth] at h
  | i, c' :: cs, 0, c, h => by
      simp only [nth, Option.some.injEq] at h
      subst h
      simp [freeTs]
  | i, c' :: cs, j + 1, c, h => by
      simp only [freeTs]
      apply List.mem_cons_of_mem
      have := mem_freeTs (nd := nd) (E := E) (O := O) (i := i + 1) (cs := cs) (j := j) h
      rw [show i + 1 + j = i + (j + 1) by omega] at this
      exact this

theorem mem_brCl {nd : NI} {L : List NI} {E : List (Eqn UV)} {O : List Goal} :
    ∀ {i : Nat} {cs : List Clause} {fs : List Bool} {j : Nat} {c : Clause}, fs.length = cs.length →
      nth cs j = some c → ∃ f, caseT L (exEqs nd (i + j) c ++ E) (premsCl (.node nd.u0 nd.u1) (i + j) c ++ O) f ∈
        brCl nd L E O i cs fs
  | _, [], _, _, _, _, h => by simp [nth] at h
  | _, _ :: _, [], _, _, hl, _ => by simp at hl
  | i, c' :: cs, f :: fs, 0, c, _, h => by
      simp only [nth, Option.some.injEq] at h
      subst h
      exact ⟨f, by simp [brCl]⟩
  | i, c' :: cs, f :: fs, j + 1, c, hl, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨f', hf'⟩ := mem_brCl (nd := nd) (L := L) (E := E) (O := O) (i := i + 1) hl h
      rw [show i + 1 + j = i + (j + 1) by omega] at hf'
      exact ⟨f', by simp only [brCl]; exact List.mem_cons_of_mem _ hf'⟩

theorem mem_splitTs {k : Nat} {g : Goal} {G : List Goal} {E : List (Eqn UV)} :
    ∀ {cs : List Clause} {ks : List Bool} {c : Clause}, ks.length = cs.length → c ∈ cs →
      ∃ kp : Bool, Task.ref (k + 1) ((if kp then premsFr k c else []) ++ G) (eqsFr k g c ++ E) ∈ splitTs k g G E cs ks
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _ => by simp at hl
  | c' :: cs, kp :: ks, c, hl, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨kp, by simp [splitTs]⟩
      · obtain ⟨kp', hk⟩ := mem_splitTs (k := k) (g := g) (G := G) (E := E) hl h
        exact ⟨kp', by simp only [splitTs]; exact List.mem_cons_of_mem _ hk⟩

theorem caseT_valid {P : Program} {ρ : Nat → Tree} {L : List NI} {E : List (Eqn UV)} {O : List Goal} {f : Bool}
    (hv : Valid P ρ (caseT L E O f)) (hE : Solves (sigStar P ρ) E) (hO : GoalsHold P (sigStar P ρ) O) :
    ∀ nd ∈ L, nd.free = true → NoFire P (nd.u0.eval (op P) ρ) (nd.u1.eval (op P) ρ) := by
  cases f with
  | true => exact (hv _ hE hO).elim
  | false => exact hv hE hO

theorem valid_cons {P : Program} {ρ : Nat → Tree} {tk : Task} {T : List Task} (h1 : Valid P ρ tk)
    (h2 : ∀ t ∈ T, Valid P ρ t) : ∀ t ∈ tk :: T, Valid P ρ t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h1
  · exact h2 t ht

theorem run_sound {fuel : Nat} {P : Program} {ρ : Nat → Tree} (hF : Functional P) :
    ∀ (n : Nat) (I : List Ins) (T : List Task), run fuel P n I T = true → ∀ tk ∈ T, Valid P ρ tk
  | _, _, [], _ => by intro tk htk; simp at htk
  | 0, _, _ :: _, h => by simp [run] at h
  | n + 1, I, .walk [] E O :: T, h => by
      simp only [run] at h
      refine valid_cons ?_ (run_sound (ρ := ρ) hF n I T h)
      intro _ _ nd hnd
      simp at hnd
  | n + 1, I, .walk (nd :: L) E O :: T, h => by
      by_cases hfree : nd.free = true
      · simp only [run, hfree, ite_true] at h
        have hall := run_sound (ρ := ρ) hF n I _ h
        have hrest : Valid P ρ (.walk L (feq nd :: E) O) := hall _ (by simp)
        refine valid_cons ?_ (fun t ht => hall t (by simp [ht]))
        intro hE hO
        have hnf : NoFire P (nd.u0.eval (op P) ρ) (nd.u1.eval (op P) ρ) := by
          intro ⟨o, hC⟩
          obtain ⟨c, hcP, θ, ha, hb, -, hp⟩ := C_inv hC
          obtain ⟨j, hj⟩ := mem_nth hcP
          obtain ⟨c', hj', hsol, hprem, -⟩ := sigStar_fire (u0 := nd.u0) (u1 := nd.u1) ⟨c, hj, ha, hb, hp⟩
          rw [hj] at hj'
          cases hj'
          have hmem := mem_freeTs (nd := nd) (E := E) (O := O) (i := 0) hj
          simp only [Nat.zero_add] at hmem
          exact hall _ (List.mem_append_left _ hmem) _ (solves_append hsol hE) (goalsHold_append hprem hO)
        have hE' : Solves (sigStar P ρ) (feq nd :: E) := by
          rw [solves_cons]
          refine ⟨?_, hE⟩
          show (atomOf (.node nd.u0 nd.u1)).inst (sigStar P ρ) =
            Tree.node ((atomOf nd.u0).inst (sigStar P ρ)) ((atomOf nd.u1).inst (sigStar P ρ))
          rw [sigStar_atomOf, sigStar_atomOf, sigStar_atomOf]
          exact op_free hnf
        intro nd' hnd' hfree'
        rcases List.mem_cons.mp hnd' with rfl | hnd'
        · exact hnf
        · exact hrest hE' hO nd' hnd' hfree'
      · have hfree' : nd.free = false := by simpa using hfree
        simp only [run, hfree', Bool.false_eq_true, ite_false] at h
        split at h
        · -- nobr
          have hall := run_sound (ρ := ρ) hF n _ _ h
          have hrest : Valid P ρ (.walk L E O) := hall _ (by simp)
          refine valid_cons ?_ (fun t ht => hall t (by simp [ht]))
          intro hE hO nd' hnd' hf
          rcases List.mem_cons.mp hnd' with rfl | hnd'
          · rw [hfree'] at hf; exact absurd hf (by decide)
          · exact hrest hE hO nd' hnd' hf
        · -- br
          next fl I' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hlen, h⟩ := h
          have hall := run_sound (ρ := ρ) hF n _ _ h
          refine valid_cons ?_ (fun t ht => hall t (List.mem_append_right _ ht))
          intro hE hO nd' hnd' hf
          rcases List.mem_cons.mp hnd' with rfl | hnd'
          · rw [hfree'] at hf; exact absurd hf (by decide)
          · cases fl with
            | nil => simp at hlen
            | cons f fs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              by_cases hfire : ∃ o, C P (nd.u0.eval (op P) ρ) (nd.u1.eval (op P) ρ) o
              · obtain ⟨o, hC⟩ := hfire
                obtain ⟨c, hcP, θ, ha, hb, -, hp⟩ := C_inv hC
                obtain ⟨j, hj⟩ := mem_nth hcP
                obtain ⟨c', hj', hsol, hprem, hCo⟩ :=
                  sigStar_fire (u0 := nd.u0) (u1 := nd.u1) ⟨c, hj, ha, hb, hp⟩
                rw [hj] at hj'
                cases hj'
                have hE' : Solves (sigStar P ρ) (exEqs nd j c ++ E) := by
                  unfold exEqs
                  rw [List.cons_append, solves_cons]
                  refine ⟨?_, solves_append hsol hE⟩
                  show (atomOf (.node nd.u0 nd.u1)).inst (sigStar P ρ) = _
                  rw [sigStar_atomOf]
                  exact op_fire hF hCo
                obtain ⟨f', hf'⟩ := mem_brCl (nd := nd) (L := L) (E := E) (O := O) (i := 0) hlen hj
                simp only [Nat.zero_add] at hf'
                have hv := hall _ (List.mem_append_left _ (by simp only [brTs]; exact List.mem_cons_of_mem _ hf'))
                exact caseT_valid hv hE' (goalsHold_append hprem hO) nd' hnd' hf
              · have hE' : Solves (sigStar P ρ) (feq nd :: E) := by
                  rw [solves_cons]
                  refine ⟨?_, hE⟩
                  show (atomOf (.node nd.u0 nd.u1)).inst (sigStar P ρ) =
                    Tree.node ((atomOf nd.u0).inst (sigStar P ρ)) ((atomOf nd.u1).inst (sigStar P ρ))
                  rw [sigStar_atomOf, sigStar_atomOf, sigStar_atomOf]
                  exact op_free hfire
                have hv := hall _ (List.mem_append_left _ (by simp only [brTs]; exact List.mem_cons_self))
                exact caseT_valid hv hE' hO nd' hnd' hf
        · exact absurd h (by decide)
  | n + 1, I, .ref k G E :: T, h => by
      simp only [run] at h
      split at h
      · -- clash
        simp only [Bool.and_eq_true] at h
        exact valid_cons (fun σ hE _ => clash_sound fuel E h.1 σ hE) (run_sound (ρ := ρ) hF n _ _ h.2)
      · -- clashSub
        simp only [Bool.and_eq_true] at h
        exact valid_cons (fun σ hE _ => clash_sound fuel _ h.1 σ (fun e he => hE e (mem_pick he)))
          (run_sound (ρ := ρ) hF n _ _ h.2)
      · -- split
        next i ks I' =>
        split at h
        · exact absurd h (by decide)
        · next g hg =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨hfresh, hlen⟩, h⟩ := h
          have hall := run_sound (ρ := ρ) hF n _ _ h
          refine valid_cons ?_ (fun t ht => hall t (by simp [ht]))
          intro σ hE hG
          have hgG : g ∈ G := nth_mem hg
          have hG' : GoalsHold P σ (dropNth G i) := fun g' hg' => hG g' (mem_of_mem_dropNth hg')
          rcases S_cases (hG g hgG) with hraw | hC
          · have hE1 : Solves σ ((g.2.2, .node g.1 g.2.1) :: E) := by
              rw [solves_cons]
              exact ⟨hraw, hE⟩
            exact hall _ List.mem_cons_self σ hE1 hG'
          · obtain ⟨c, hc, θ, ha, hb, ho, hp⟩ := C_inv hC
            simp only [freshB, Bool.and_eq_true] at hfresh
            obtain ⟨hfG, hfE⟩ := hfresh
            have hfg := List.all_eq_true.mp hfG g hgG
            simp only [Bool.and_eq_true] at hfg
            have hfG' : (dropNth G i).all (fun g => noFr k g.1 && noFr k g.2.1 && noFr k g.2.2) = true :=
              List.all_eq_true.mpr (fun g' hg' => List.all_eq_true.mp hfG g' (mem_of_mem_dropNth hg'))
            obtain ⟨kp, hkp⟩ := mem_splitTs (k := k) (g := g) (G := dropNth G i) (E := E) hlen hc
            have hv := hall _ (List.mem_cons_of_mem _ (List.mem_append_left _ hkp))
            apply hv (upd σ k θ)
            · refine solves_append ?_ (fresh_solves hfE hE)
              unfold eqsFr
              rw [solves_cons, solves_cons, solves_cons]
              refine ⟨?_, ?_, ?_, fun e he => by simp at he⟩
              · show g.1.inst (upd σ k θ) = (frCopy k c.head.1).inst (upd σ k θ)
                rw [upd_noFr _ hfg.1.1, frCopy_inst, ha]
              · show g.2.1.inst (upd σ k θ) = (frCopy k c.head.2.1).inst (upd σ k θ)
                rw [upd_noFr _ hfg.1.2, frCopy_inst, hb]
              · show g.2.2.inst (upd σ k θ) = (frCopy k c.head.2.2).inst (upd σ k θ)
                rw [upd_noFr _ hfg.2, frCopy_inst, ho]
            · refine goalsHold_append ?_ (fresh_goals hfG' hG')
              cases kp with
              | false => intro g' hg'; simp at hg'
              | true =>
                intro g' hg'
                simp only [ite_true, premsFr, List.mem_map] at hg'
                obtain ⟨pr, hpr, rfl⟩ := hg'
                show S P ((frCopy k pr.1).inst (upd σ k θ)) ((frCopy k pr.2.1).inst (upd σ k θ))
                  ((frCopy k pr.2.2).inst (upd σ k θ))
                rw [frCopy_inst, frCopy_inst, frCopy_inst]
                exact hp pr hpr
      · exact absurd h (by decide)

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

def factBeq (f g : MTm.Fact) : Bool := Term.beq f.1 g.1 && Term.beq f.2.1 g.2.1 && Term.beq f.2.2 g.2.2

theorem eq_of_factBeq {f g : MTm.Fact} (h : factBeq f g = true) : f = g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp only [factBeq, Bool.and_eq_true] at h
  rw [Term.eq_of_beq' h.1.1, Term.eq_of_beq' h.1.2, Term.eq_of_beq' h.2]

def premOK (F : List MTm.Fact) (f : MTm.Fact) : Bool :=
  Term.beq f.2.2 (.node f.1 f.2.1) || F.any (fun g => factBeq g f)

def rootOK (P : Program) (x : Nat) (m0 m1 : MTm) (k : Nat) (τ : List (Term UV)) : Bool :=
  match nth P k with
  | none => false
  | some c =>
    Term.beq (c.head.1.bind (tauOf τ)) m0.sym && Term.beq (c.head.2.1.bind (tauOf τ)) m1.sym &&
      Term.beq (c.head.2.2.bind (tauOf τ)) (.var (.law x)) &&
      c.prem.all (fun pr => premOK (m0.facts ++ m1.facts)
        (pr.1.bind (tauOf τ), pr.2.1.bind (tauOf τ), pr.2.2.bind (tauOf τ)))

/-- The criterion: `steps` bounds the machine, `I` is the instruction stream found by the search. -/
def check (fuel steps : Nat) (P : Program) (x : Nat) (t : Term Nat) (m0 m1 : MTm) (k : Nat)
    (τ : List (Term UV)) (I : List Ins) : Bool :=
  Term.beq t (.node m0.erase m1.erase) && funcCheck fuel P &&
    run fuel P steps I [.walk (m0.flatten ++ m1.flatten) [] []] && rootOK P x m0 m1 k τ

theorem check_sound {fuel steps : Nat} {P : Program} {x : Nat} {t : Term Nat} {m0 m1 : MTm}
    {k : Nat} {τ : List (Term UV)} {I : List Ins} (h : check fuel steps P x t m0 m1 k τ I = true) :
    ∀ ρ : Nat → Tree, t.eval (op P) ρ = ρ x := by
  intro ρ
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hfc⟩, hex⟩, hroot⟩ := h
  have ht' := Term.eq_of_beq' ht
  have hF := funcCheck_sound hfc
  have hv := run_sound (ρ := ρ) hF _ _ _ hex _ List.mem_cons_self
  have hnf := hv (fun e he => by simp at he) (fun g hg => by simp at hg)
  have h0 : MTm.AllFree P ρ m0 := fun n hn => hnf n (List.mem_append_left _ hn)
  have h1 : MTm.AllFree P ρ m1 := fun n hn => hnf n (List.mem_append_right _ hn)
  have g0 := MTm.good m0 h0
  have g1 := MTm.good m1 h1
  subst ht'
  show op P (m0.erase.eval (op P) ρ) (m1.erase.eval (op P) ρ) = ρ x
  rw [← g0, ← g1]
  unfold rootOK at hroot
  split at hroot
  · exact absurd hroot (by decide)
  · next c hc =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hroot
    obtain ⟨⟨⟨hh0, hh1⟩, hho⟩, hprem⟩ := hroot
    have hh0' := Term.eq_of_beq' hh0
    have hh1' := Term.eq_of_beq' hh1
    have hho' := Term.eq_of_beq' hho
    apply op_fire hF
    have e0 : c.head.1.inst (fun v => (tauOf τ v).inst (sigStar P ρ)) = m0.sym.inst (sigStar P ρ) := by
      rw [← hh0', Term.inst_bind]
    have e1 : c.head.2.1.inst (fun v => (tauOf τ v).inst (sigStar P ρ)) = m1.sym.inst (sigStar P ρ) := by
      rw [← hh1', Term.inst_bind]
    have eo : c.head.2.2.inst (fun v => (tauOf τ v).inst (sigStar P ρ)) = ρ x := by
      rw [← Term.inst_bind, hho']
      rfl
    rw [← e0, ← e1, ← eo]
    apply C.fire c _ (nth_mem hc)
    intro pr hpr
    have hp := hprem pr hpr
    simp only [premOK, Bool.or_eq_true, List.any_eq_true] at hp
    rw [← Term.inst_bind, ← Term.inst_bind, ← Term.inst_bind]
    rcases hp with hraw | ⟨f, hf, hfeq⟩
    · rw [Term.eq_of_beq' hraw]
      exact S.free _ _
    · have hfe := eq_of_factBeq hfeq
      subst hfe
      rcases List.mem_append.mp hf with hf | hf
      · exact MTm.facts_sound m0 h0 _ hf
      · exact MTm.facts_sound m1 h1 _ hf

/-- Packaged form used by the per-law files. -/
theorem law_holds {fuel steps : Nat} {P : Program} {x : Nat} {t : Term Nat} {m0 m1 : MTm}
    {k : Nat} {τ : List (Term UV)} {I : List Ins} (h : check fuel steps P x t m0 m1 k τ I = true)
    (ρ : Nat → Tree) : ρ x = t.eval (op P) ρ :=
  (check_sound h ρ).symm

theorem tree_nontrivial : Tree.atom 0 ≠ Tree.atom 1 := by decide

end ClauseReflect

#print axioms ClauseReflect.check_sound
#print axioms ClauseReflect.law_holds

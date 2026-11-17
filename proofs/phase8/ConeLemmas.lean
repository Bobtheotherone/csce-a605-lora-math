/-!
# Cone lemmas (lab phase 8, 2026-11-17).  Core Lean 4, no imports.

The order facts behind "certified cones" in the repair loop of the paper (D6.3, D6.5, D12.1):

Part 1, magma laws ordered by instantiation.
* `holds_instance`   a model of a law is a model of every substitution instance
* `nontrivial_down`  (down)  a law with a model with two distinct elements: so has every instance
* `collapses_up`     (up)    an instance that forces a one-point model: so does the more general law
* `cone_disjoint`    no instance of a certified nontrivial law collapses

Part 2, the abstract repair menu of D6.3 (hypotheses compared by strength).
* `r1_stronger`      sufficiency (R1) is kept by every stronger hypothesis
* `r2_weaker`, `r3_weaker`   non-vacuity (R2) and nontriviality (R3) are kept by every weaker hypothesis, with the
                     SAME witness model
* `certified_convex` the certified set R1 /\ R2 /\ R3 is order-convex
* `ng_mono`          for the negated generalisations of D6.5, a smaller literal set gives a stronger hypothesis
* `refuter_prunes`   a countermodel of the source sequent that satisfies H refutes (R1) for every hypothesis it satisfies
-/

namespace MDLab.Cone

/-! ## Part 1: magma laws and instances -/

inductive Tm where
  | var : Nat → Tm
  | op : Tm → Tm → Tm

def Tm.eval {M : Type} (f : M → M → M) (ρ : Nat → M) : Tm → M
  | .var n => ρ n
  | .op a b => f (a.eval f ρ) (b.eval f ρ)

def Tm.subst (σ : Nat → Tm) : Tm → Tm
  | .var n => σ n
  | .op a b => .op (a.subst σ) (b.subst σ)

theorem eval_subst {M : Type} (f : M → M → M) (ρ : Nat → M) (σ : Nat → Tm) (t : Tm) :
    (t.subst σ).eval f ρ = t.eval f (fun n => (σ n).eval f ρ) := by
  induction t with
  | var n => rfl
  | op a b iha ihb => simp [Tm.subst, Tm.eval, iha, ihb]

/-- the law `l = r` holds in the magma `(M, f)` -/
def Holds {M : Type} (f : M → M → M) (l r : Tm) : Prop :=
  ∀ ρ : Nat → M, l.eval f ρ = r.eval f ρ

/-- a model of a law is a model of every instance -/
theorem holds_instance {M : Type} (f : M → M → M) (l r : Tm) (σ : Nat → Tm) (h : Holds f l r) :
    Holds f (l.subst σ) (r.subst σ) := by
  intro ρ
  rw [eval_subst, eval_subst]
  exact h _

/-- the shape of ALPS's `AustinGoal`: a model with two distinct elements -/
def Nontrivial (l r : Tm) : Prop :=
  ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧ Holds f l r

/-- the shape of ALPS's `TrivialGoal`: every model is a point -/
def Collapses (l r : Tm) : Prop :=
  ∀ (M : Type) (f : M → M → M), Holds f l r → ∀ a b : M, a = b

/-- (down) nontriviality passes to every instance, with the same model -/
theorem nontrivial_down (l r : Tm) (σ : Nat → Tm) (h : Nontrivial l r) :
    Nontrivial (l.subst σ) (r.subst σ) := by
  obtain ⟨M, f, hne, hh⟩ := h
  exact ⟨M, f, hne, holds_instance f l r σ hh⟩

/-- (up) a collapse of an instance is a collapse of the more general law -/
theorem collapses_up (l r : Tm) (σ : Nat → Tm) (h : Collapses (l.subst σ) (r.subst σ)) :
    Collapses l r := by
  intro M f hh a b
  exact h M f (holds_instance f l r σ hh) a b

theorem not_both (l r : Tm) (h1 : Nontrivial l r) (h2 : Collapses l r) : False := by
  obtain ⟨M, f, ⟨a, b, hab⟩, hh⟩ := h1
  exact hab (h2 M f hh a b)

/-- the down-cone of a certified nontrivial law contains no collapsing law -/
theorem cone_disjoint (l r : Tm) (σ : Nat → Tm) (h1 : Nontrivial l r) :
    ¬ Collapses (l.subst σ) (r.subst σ) :=
  fun h2 => not_both _ _ (nontrivial_down l r σ h1) h2

/-- `l = r` entails `l' = r'`: every magma that satisfies the first satisfies the second.  Instantiation and
rewriting with the first law are two computable ways to establish it. -/
def Entails (l r l' r' : Tm) : Prop :=
  ∀ (M : Type) (f : M → M → M), Holds f l r → Holds f l' r'

theorem instance_entails (l r : Tm) (σ : Nat → Tm) : Entails l r (l.subst σ) (r.subst σ) :=
  fun _ f h => holds_instance f l r σ h

/-- the ledger lemma: a certified nontrivial law settles every law it entails (the whole down-cone in the
entailment order, not only its instances) -/
theorem nontrivial_of_entails (l r l' r' : Tm) (h : Entails l r l' r') (hn : Nontrivial l r) :
    Nontrivial l' r' := by
  obtain ⟨M, f, hne, hh⟩ := hn
  exact ⟨M, f, hne, h M f hh⟩

/-- and a collapse travels the other way along entailment -/
theorem collapses_of_entails (l r l' r' : Tm) (h : Entails l r l' r') (hc : Collapses l' r') :
    Collapses l r :=
  fun M f hh a b => hc M f (h M f hh) a b

theorem entails_trans (l r l' r' l'' r'' : Tm) (h1 : Entails l r l' r') (h2 : Entails l' r' l'' r'') :
    Entails l r l'' r'' :=
  fun M f hh => h2 M f (h1 M f hh)

/-- substitutions compose, so "is an instance of" is transitive and the cones are closed -/
theorem subst_subst (σ τ : Nat → Tm) (t : Tm) :
    (t.subst σ).subst τ = t.subst (fun n => (σ n).subst τ) := by
  induction t with
  | var n => rfl
  | op a b iha ihb => simp [Tm.subst, iha, ihb]

/-! ## Part 2: the repair menu of D6.3 -/

section Menu

variable {Mdl Hyp : Type}

/-- `H` is at least as strong as `H'`: every model of `H` is a model of `H'` -/
def Stronger (sat : Mdl → Hyp → Prop) (H H' : Hyp) : Prop := ∀ m, sat m H → sat m H'

/-- (R1) sufficiency, read semantically: every model of the context and of `H` satisfies the conclusion -/
def R1 (sat : Mdl → Hyp → Prop) (ctx concl : Mdl → Prop) (H : Hyp) : Prop :=
  ∀ m, ctx m → sat m H → concl m

/-- (R2) non-vacuity: a model of the context and of `H` -/
def R2 (sat : Mdl → Hyp → Prop) (ctx : Mdl → Prop) (H : Hyp) : Prop :=
  ∃ m, ctx m ∧ sat m H

/-- (R3) nontriviality: in the base theory `H` does not give the conclusion -/
def R3 (sat : Mdl → Hyp → Prop) (ctx0 concl : Mdl → Prop) (H : Hyp) : Prop :=
  ∃ m, ctx0 m ∧ sat m H ∧ ¬ concl m

theorem r1_stronger (sat : Mdl → Hyp → Prop) (ctx concl : Mdl → Prop) {H H' : Hyp}
    (hs : Stronger sat H H') (h : R1 sat ctx concl H') : R1 sat ctx concl H :=
  fun m hc hm => h m hc (hs m hm)

theorem r2_weaker (sat : Mdl → Hyp → Prop) (ctx : Mdl → Prop) {H H' : Hyp}
    (hs : Stronger sat H H') (h : R2 sat ctx H) : R2 sat ctx H' :=
  let ⟨m, hc, hm⟩ := h
  ⟨m, hc, hs m hm⟩

theorem r3_weaker (sat : Mdl → Hyp → Prop) (ctx0 concl : Mdl → Prop) {H H' : Hyp}
    (hs : Stronger sat H H') (h : R3 sat ctx0 concl H) : R3 sat ctx0 concl H' :=
  let ⟨m, hc, hm, hn⟩ := h
  ⟨m, hc, hs m hm, hn⟩

/-- the certified set is order-convex: between a certified stronger and a certified weaker hypothesis
everything is certified -/
theorem certified_convex (sat : Mdl → Hyp → Prop) (ctx ctx0 concl : Mdl → Prop) {H₁ H H₂ : Hyp}
    (h1 : Stronger sat H₁ H) (h2 : Stronger sat H H₂)
    (c1 : R2 sat ctx H₁ ∧ R3 sat ctx0 concl H₁) (c2 : R1 sat ctx concl H₂) :
    R1 sat ctx concl H ∧ R2 sat ctx H ∧ R3 sat ctx0 concl H :=
  ⟨r1_stronger sat ctx concl h2 c2, r2_weaker sat ctx h1 c1.1, r3_weaker sat ctx0 concl h1 c1.2⟩

/-- a failed (R2) is inherited by every stronger hypothesis, a failed (R1) by every weaker one -/
theorem r2_fail_stronger (sat : Mdl → Hyp → Prop) (ctx : Mdl → Prop) {H H' : Hyp}
    (hs : Stronger sat H H') (h : ¬ R2 sat ctx H') : ¬ R2 sat ctx H :=
  fun h2 => h (r2_weaker sat ctx hs h2)

theorem r1_fail_weaker (sat : Mdl → Hyp → Prop) (ctx concl : Mdl → Prop) {H H' : Hyp}
    (hs : Stronger sat H H') (h : ¬ R1 sat ctx concl H) : ¬ R1 sat ctx concl H' :=
  fun h1 => h (r1_stronger sat ctx concl hs h1)

/-- a countermodel of the source sequent (context holds, conclusion fails) refutes (R1) for EVERY hypothesis it
satisfies: the pruned set of one certified failure (T6.4(iii)) is a whole cone, not a point -/
theorem refuter_prunes (sat : Mdl → Hyp → Prop) (ctx concl : Mdl → Prop) (m : Mdl)
    (hc : ctx m) (hn : ¬ concl m) (H : Hyp) (hm : sat m H) : ¬ R1 sat ctx concl H :=
  fun h => hn (h m hc hm)

end Menu

/-! ### the negated generalisations of D6.5 -/

section NG

variable {Mdl Asg Lit : Type}

/-- `H_S = ∀ x̄, ¬ ⋀ S` holds in `m`: no assignment satisfies all literals of `S` -/
def NGsat (lit : Mdl → Asg → Lit → Prop) (m : Mdl) (S : Lit → Prop) : Prop :=
  ∀ b : Asg, ¬ ∀ ℓ, S ℓ → lit m b ℓ

/-- a smaller literal set gives a stronger hypothesis -/
theorem ng_mono (lit : Mdl → Asg → Lit → Prop) {S S' : Lit → Prop} (hSS : ∀ ℓ, S ℓ → S' ℓ) :
    Stronger (NGsat lit) S S' :=
  fun _ h b hall => h b (fun ℓ hℓ => hall ℓ (hSS ℓ hℓ))

/-- L6.6: the countermodel that generated the diagram falsifies every candidate drawn from it -/
theorem ng_excludes (lit : Mdl → Asg → Lit → Prop) (m : Mdl) (a : Asg) (S : Lit → Prop)
    (hdiag : ∀ ℓ, S ℓ → lit m a ℓ) : ¬ NGsat lit m S :=
  fun h => h a hdiag

end NG

end MDLab.Cone

#print axioms MDLab.Cone.holds_instance
#print axioms MDLab.Cone.nontrivial_down
#print axioms MDLab.Cone.collapses_up
#print axioms MDLab.Cone.cone_disjoint
#print axioms MDLab.Cone.subst_subst
#print axioms MDLab.Cone.nontrivial_of_entails
#print axioms MDLab.Cone.collapses_of_entails
#print axioms MDLab.Cone.entails_trans
#print axioms MDLab.Cone.certified_convex
#print axioms MDLab.Cone.r2_fail_stronger
#print axioms MDLab.Cone.r1_fail_weaker
#print axioms MDLab.Cone.refuter_prunes
#print axioms MDLab.Cone.ng_mono
#print axioms MDLab.Cone.ng_excludes

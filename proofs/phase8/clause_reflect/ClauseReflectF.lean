import ClauseReflect

/-!
# ClauseReflectF: functionality through the premises (extension of ClauseReflect v2)

Swarm role B2, 2026-11-20.  `ClauseReflect.funcCheck` needs every head output variable among the head inputs and
non-unifiable heads.  Here functionality is certified instead by a second certificate-guided machine whose
leaves are `clash` (no instance) or `same` (the solved form of the equations maps both outputs to the same term):
for every ordered pair of clauses `(c, c')`, copies `fr 0`/`fr 1` with equal head inputs and all premises
satisfied must have equal outputs.  Premises are split (raw or fired by a fresh copy) as in `ClauseReflect.run`.

Main theorem: `checkF_sound : checkF ... = true → ∀ ρ, t.eval (op P) ρ = ρ x`.
The module ClauseReflect is not changed; certificates made with it stay valid.
-/

namespace ClauseReflect

/-! ## Solved forms (forward soundness of Robinson's algorithm) -/

section Solve
variable {V : Type} [BEq V] [LawfulBEq V]

/-- Robinson's algorithm recording its bindings (newest first); `none` on clash or out of fuel. -/
def solve : Nat → List (Eqn V) → List (V × Term V) → Option (List (V × Term V))
  | 0, _, _ => none
  | _ + 1, [], B => some B
  | n + 1, (.node a b, .node c d) :: E, B => solve n ((a, c) :: (b, d) :: E) B
  | n + 1, (.var v, .var w) :: E, B =>
      if v == w then solve n E B else solve n (substEqs v (.var w) E) ((v, .var w) :: B)
  | n + 1, (.var v, .node a b) :: E, B =>
      if (Term.node a b).occurs v then none else solve n (substEqs v (.node a b) E) ((v, .node a b) :: B)
  | n + 1, (.node a b, .var v) :: E, B =>
      if (Term.node a b).occurs v then none else solve n (substEqs v (.node a b) E) ((v, .node a b) :: B)

def BindsOK (σ : V → Tree) (B : List (V × Term V)) : Prop := ∀ b ∈ B, σ b.1 = b.2.inst σ

omit [BEq V] [LawfulBEq V] in
theorem bindsOK_cons {σ : V → Tree} {b : V × Term V} {B : List (V × Term V)} (h1 : σ b.1 = b.2.inst σ)
    (h2 : BindsOK σ B) : BindsOK σ (b :: B) := by
  intro b' hb'
  rcases List.mem_cons.mp hb' with rfl | hb'
  · exact h1
  · exact h2 b' hb'

theorem solve_sound : ∀ (n : Nat) (E : List (Eqn V)) (B B' : List (V × Term V)), solve n E B = some B' →
    ∀ σ, Solves σ E → BindsOK σ B → BindsOK σ B'
  | 0, _, _, _, h, _, _, _ => by simp [solve] at h
  | n + 1, [], B, B', h, σ, _, hB => by
      simp only [solve, Option.some.injEq] at h
      subst h
      exact hB
  | n + 1, (.node a b, .node c d) :: E, B, B', h, σ, hs, hB => by
      simp only [solve] at h
      apply solve_sound n _ B B' h σ _ hB
      rw [solves_cons] at hs
      obtain ⟨h0, hE⟩ := hs
      have h0' : Tree.node (a.inst σ) (b.inst σ) = Tree.node (c.inst σ) (d.inst σ) := h0
      simp only [Tree.node.injEq] at h0'
      rw [solves_cons, solves_cons]
      exact ⟨h0'.1, h0'.2, hE⟩
  | n + 1, (.var v, .var w) :: E, B, B', h, σ, hs, hB => by
      simp only [solve] at h
      rw [solves_cons] at hs
      obtain ⟨h0, hE⟩ := hs
      split at h
      · exact solve_sound n E B B' h σ hE hB
      · exact solve_sound n _ _ B' h σ (solves_substEqs h0 hE) (bindsOK_cons h0 hB)
  | n + 1, (.var v, .node a b) :: E, B, B', h, σ, hs, hB => by
      simp only [solve] at h
      rw [solves_cons] at hs
      obtain ⟨h0, hE⟩ := hs
      split at h
      · simp at h
      · exact solve_sound n _ _ B' h σ (solves_substEqs h0 hE) (bindsOK_cons h0 hB)
  | n + 1, (.node a b, .var v) :: E, B, B', h, σ, hs, hB => by
      simp only [solve] at h
      rw [solves_cons] at hs
      obtain ⟨h0, hE⟩ := hs
      split at h
      · simp at h
      · exact solve_sound n _ _ B' h σ (solves_substEqs h0.symm hE) (bindsOK_cons h0.symm hB)

/-- Apply the bindings, oldest first. -/
def normB (B : List (V × Term V)) (s : Term V) : Term V := B.foldr (fun b acc => subst1 b.1 b.2 acc) s

theorem normB_inst {σ : V → Tree} : ∀ {B : List (V × Term V)}, BindsOK σ B → ∀ s, (normB B s).inst σ = s.inst σ
  | [], _, s => rfl
  | b :: B, hB, s => by
      show (subst1 b.1 b.2 (normB B s)).inst σ = s.inst σ
      rw [inst_subst1 (hB b List.mem_cons_self), normB_inst (fun b' hb' => hB b' (List.mem_cons_of_mem b hb'))]

end Solve

/-! ## The equality machine -/

inductive EIns where
  | clash : EIns
  | same : EIns
  | split : Nat → List Bool → EIns

/-- `(k, G, E, s, t)`: every assignment solving `E` with all goals `G` makes `s` and `t` equal. -/
structure ETask where
  k : Nat
  G : List Goal
  E : List (Eqn UV)
  s : Term UV
  t : Term UV

def esplitTs (k : Nat) (g : Goal) (G : List Goal) (E : List (Eqn UV)) (s t : Term UV) :
    List Clause → List Bool → List ETask
  | c :: cs, kp :: ks => ⟨k + 1, (if kp then premsFr k c else []) ++ G, eqsFr k g c ++ E, s, t⟩ ::
      esplitTs k g G E s t cs ks
  | _, _ => []

def sameB (fuel : Nat) (E : List (Eqn UV)) (s t : Term UV) : Bool :=
  match solve fuel E [] with
  | some B => Term.beq (normB B s) (normB B t)
  | none => false

def erun (fuel : Nat) (P : Program) : Nat → List EIns → List ETask → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | n + 1, .clash :: I, tk :: T => clash fuel tk.E && erun fuel P n I T
  | n + 1, .same :: I, tk :: T => sameB fuel tk.E tk.s tk.t && erun fuel P n I T
  | n + 1, .split i ks :: I, tk :: T =>
      match nth tk.G i with
      | none => false
      | some g => freshB tk.k tk.G tk.E && noFr tk.k tk.s && noFr tk.k tk.t && (ks.length == P.length) &&
          erun fuel P n I (⟨tk.k, dropNth tk.G i, (g.2.2, .node g.1 g.2.1) :: tk.E, tk.s, tk.t⟩ ::
            (esplitTs tk.k g (dropNth tk.G i) tk.E tk.s tk.t P ks ++ T))
  | _ + 1, [], _ :: _ => false

def EValid (P : Program) (tk : ETask) : Prop :=
  ∀ σ, Solves σ tk.E → GoalsHold P σ tk.G → tk.s.inst σ = tk.t.inst σ

theorem mem_esplitTs {k : Nat} {g : Goal} {G : List Goal} {E : List (Eqn UV)} {s t : Term UV} :
    ∀ {cs : List Clause} {ks : List Bool} {c : Clause}, ks.length = cs.length → c ∈ cs →
      ∃ kp : Bool, (⟨k + 1, (if kp then premsFr k c else []) ++ G, eqsFr k g c ++ E, s, t⟩ : ETask) ∈
        esplitTs k g G E s t cs ks
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _ => by simp at hl
  | c' :: cs, kp :: ks, c, hl, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨kp, by simp [esplitTs]⟩
      · obtain ⟨kp', hk⟩ := mem_esplitTs (k := k) (g := g) (G := G) (E := E) (s := s) (t := t) hl h
        exact ⟨kp', by simp only [esplitTs]; exact List.mem_cons_of_mem _ hk⟩

theorem evalid_cons {P : Program} {tk : ETask} {T : List ETask} (h1 : EValid P tk)
    (h2 : ∀ t ∈ T, EValid P t) : ∀ t ∈ tk :: T, EValid P t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h1
  · exact h2 t ht

theorem erun_sound {fuel : Nat} {P : Program} :
    ∀ (n : Nat) (I : List EIns) (T : List ETask), erun fuel P n I T = true → ∀ tk ∈ T, EValid P tk
  | _, _, [], _ => by intro tk htk; simp at htk
  | 0, _, _ :: _, h => by simp [erun] at h
  | n + 1, .clash :: I, tk :: T, h => by
      simp only [erun, Bool.and_eq_true] at h
      exact evalid_cons (fun σ hE _ => (clash_sound fuel tk.E h.1 σ hE).elim) (erun_sound n I T h.2)
  | n + 1, .same :: I, tk :: T, h => by
      simp only [erun, Bool.and_eq_true] at h
      refine evalid_cons ?_ (erun_sound n I T h.2)
      intro σ hE _
      have h1 := h.1
      unfold sameB at h1
      split at h1
      · next B hB =>
        have hb := solve_sound fuel tk.E [] B hB σ hE (fun b hb => by simp at hb)
        rw [← normB_inst hb tk.s, ← normB_inst hb tk.t, Term.eq_of_beq' h1]
      · exact absurd h1 (by decide)
  | n + 1, .split i ks :: I, tk :: T, h => by
      simp only [erun] at h
      split at h
      · exact absurd h (by decide)
      · next g hg =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hfresh, hfs⟩, hft⟩, hlen⟩, h⟩ := h
        have hall := erun_sound n _ _ h
        refine evalid_cons ?_ (fun t ht => hall t (by simp [ht]))
        intro σ hE hG
        have hgG : g ∈ tk.G := nth_mem hg
        have hG' : GoalsHold P σ (dropNth tk.G i) := fun g' hg' => hG g' (mem_of_mem_dropNth hg')
        rcases S_cases (hG g hgG) with hraw | hC
        · have hE1 : Solves σ ((g.2.2, .node g.1 g.2.1) :: tk.E) := by
            rw [solves_cons]
            exact ⟨hraw, hE⟩
          exact hall _ List.mem_cons_self σ hE1 hG'
        · obtain ⟨c, hc, θ, ha, hb, ho, hp⟩ := C_inv hC
          simp only [freshB, Bool.and_eq_true] at hfresh
          obtain ⟨hfG, hfE⟩ := hfresh
          have hfg := List.all_eq_true.mp hfG g hgG
          simp only [Bool.and_eq_true] at hfg
          have hfG' : (dropNth tk.G i).all (fun g => noFr tk.k g.1 && noFr tk.k g.2.1 && noFr tk.k g.2.2) = true :=
            List.all_eq_true.mpr (fun g' hg' => List.all_eq_true.mp hfG g' (mem_of_mem_dropNth hg'))
          obtain ⟨kp, hkp⟩ := mem_esplitTs (k := tk.k) (g := g) (G := dropNth tk.G i) (E := tk.E)
            (s := tk.s) (t := tk.t) hlen hc
          have hv := hall _ (List.mem_cons_of_mem _ (List.mem_append_left _ hkp))
          have key := hv (upd σ tk.k θ) ?_ ?_
          · simp only at key
            rw [upd_noFr _ hfs, upd_noFr _ hft] at key
            exact key
          · refine solves_append ?_ (fresh_solves hfE hE)
            unfold eqsFr
            rw [solves_cons, solves_cons, solves_cons]
            refine ⟨?_, ?_, ?_, fun e he => by simp at he⟩
            · show g.1.inst (upd σ tk.k θ) = (frCopy tk.k c.head.1).inst (upd σ tk.k θ)
              rw [upd_noFr _ hfg.1.1, frCopy_inst, ha]
            · show g.2.1.inst (upd σ tk.k θ) = (frCopy tk.k c.head.2.1).inst (upd σ tk.k θ)
              rw [upd_noFr _ hfg.1.2, frCopy_inst, hb]
            · show g.2.2.inst (upd σ tk.k θ) = (frCopy tk.k c.head.2.2).inst (upd σ tk.k θ)
              rw [upd_noFr _ hfg.2, frCopy_inst, ho]
          · refine goalsHold_append ?_ (fresh_goals hfG' hG')
            cases kp with
            | false => intro g' hg'; simp at hg'
            | true =>
              intro g' hg'
              simp only [ite_true, premsFr, List.mem_map] at hg'
              obtain ⟨pr, hpr, rfl⟩ := hg'
              show S P ((frCopy tk.k pr.1).inst (upd σ tk.k θ)) ((frCopy tk.k pr.2.1).inst (upd σ tk.k θ))
                ((frCopy tk.k pr.2.2).inst (upd σ tk.k θ))
              rw [frCopy_inst, frCopy_inst, frCopy_inst]
              exact hp pr hpr
  | _ + 1, [], _ :: _, h => by simp [erun] at h

/-! ## Functionality from the equality machine -/

def pairTask (c c' : Clause) : ETask :=
  ⟨2, premsFr 0 c ++ premsFr 1 c',
   [(frCopy 0 c.head.1, frCopy 1 c'.head.1), (frCopy 0 c.head.2.1, frCopy 1 c'.head.2.1)],
   frCopy 0 c.head.2.2, frCopy 1 c'.head.2.2⟩

def pairsT (P : Program) : List Clause → List ETask
  | [] => []
  | c :: cs => P.map (fun c' => pairTask c c') ++ pairsT P cs

theorem mem_pairsT {P : Program} {c c' : Clause} (hc' : c' ∈ P) :
    ∀ {cs : List Clause}, c ∈ cs → pairTask c c' ∈ pairsT P cs
  | [], h => by simp at h
  | d :: cs, h => by
      simp only [pairsT, List.mem_append, List.mem_map]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨c', hc', rfl⟩
      · exact Or.inr (mem_pairsT hc' h)

def funcCheck2 (fuel steps : Nat) (P : Program) (IF : List EIns) : Bool :=
  erun fuel P steps IF (pairsT P P)

theorem noFr_frCopy (k k' : Nat) (h : k ≠ k') : ∀ p : Term Nat, noFr k' (frCopy k p) = true
  | .var v => by simp [frCopy, Term.map, noFr, notFr, h]
  | .node a b => by
      simp only [frCopy, Term.map, noFr, Bool.and_eq_true]
      exact ⟨noFr_frCopy k k' h a, noFr_frCopy k k' h b⟩

theorem frCopy0_inst (σ : UV → Tree) (θ θ' : Nat → Tree) (p : Term Nat) :
    (frCopy 0 p).inst (upd (upd σ 0 θ) 1 θ') = p.inst θ := by
  rw [upd_noFr _ (noFr_frCopy 0 1 (by decide) p), frCopy_inst]

theorem funcCheck2_sound {fuel steps : Nat} {P : Program} {IF : List EIns} (h : funcCheck2 fuel steps P IF = true) :
    Functional P := by
  intro a b o o' h1 h2
  obtain ⟨c, hc, θ, ha, hb, ho, hp⟩ := C_inv h1
  obtain ⟨c', hc', θ', ha', hb', ho', hp'⟩ := C_inv h2
  have hv := erun_sound _ _ _ h (pairTask c c') (mem_pairsT hc' hc)
  let σ : UV → Tree := upd (upd (fun _ => Tree.atom 0) 0 θ) 1 θ'
  have key := hv σ ?_ ?_
  · simp only [pairTask] at key
    rw [frCopy0_inst, frCopy_inst] at key
    rw [← ho, ← ho']
    exact key
  · simp only [pairTask]
    rw [solves_cons, solves_cons]
    refine ⟨?_, ?_, fun e he => by simp at he⟩
    · show (frCopy 0 c.head.1).inst σ = (frCopy 1 c'.head.1).inst σ
      rw [frCopy0_inst, frCopy_inst, ha, ha']
    · show (frCopy 0 c.head.2.1).inst σ = (frCopy 1 c'.head.2.1).inst σ
      rw [frCopy0_inst, frCopy_inst, hb, hb']
  · simp only [pairTask]
    apply goalsHold_append
    · intro g hg
      simp only [premsFr, List.mem_map] at hg
      obtain ⟨pr, hpr, rfl⟩ := hg
      show S P ((frCopy 0 pr.1).inst σ) ((frCopy 0 pr.2.1).inst σ) ((frCopy 0 pr.2.2).inst σ)
      rw [frCopy0_inst, frCopy0_inst, frCopy0_inst]
      exact hp pr hpr
    · intro g hg
      simp only [premsFr, List.mem_map] at hg
      obtain ⟨pr, hpr, rfl⟩ := hg
      show S P ((frCopy 1 pr.1).inst σ) ((frCopy 1 pr.2.1).inst σ) ((frCopy 1 pr.2.2).inst σ)
      rw [frCopy_inst, frCopy_inst, frCopy_inst]
      exact hp' pr hpr

/-! ## The criterion with certified functionality -/

def checkF (fuel steps : Nat) (P : Program) (x : Nat) (t : Term Nat) (m0 m1 : MTm) (k : Nat)
    (τ : List (Term UV)) (I : List Ins) (IF : List EIns) : Bool :=
  Term.beq t (.node m0.erase m1.erase) && funcCheck2 fuel steps P IF &&
    run fuel P steps I [.walk (m0.flatten ++ m1.flatten) [] []] && rootOK P x m0 m1 k τ

theorem checkF_sound {fuel steps : Nat} {P : Program} {x : Nat} {t : Term Nat} {m0 m1 : MTm}
    {k : Nat} {τ : List (Term UV)} {I : List Ins} {IF : List EIns}
    (h : checkF fuel steps P x t m0 m1 k τ I IF = true) : ∀ ρ : Nat → Tree, t.eval (op P) ρ = ρ x := by
  intro ρ
  simp only [checkF, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hfc⟩, hex⟩, hroot⟩ := h
  have ht' := Term.eq_of_beq' ht
  have hF := funcCheck2_sound hfc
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

theorem law_holdsF {fuel steps : Nat} {P : Program} {x : Nat} {t : Term Nat} {m0 m1 : MTm}
    {k : Nat} {τ : List (Term UV)} {I : List Ins} {IF : List EIns}
    (h : checkF fuel steps P x t m0 m1 k τ I IF = true) (ρ : Nat → Tree) : ρ x = t.eval (op P) ρ :=
  (checkF_sound h ρ).symm

end ClauseReflect

#print axioms ClauseReflect.checkF_sound
#print axioms ClauseReflect.law_holdsF

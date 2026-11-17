# Phase 8: the cone calculus of certified obstructions

Working note of the lab agent, started 2026-11-17 02:35 under `LORA_PHASE_DIRECTIVE.md`. Everything here is stated on
David's objects: the repair menu (D6.3, D6.5, D12.1), the certified set V(s), the countermodel ledger and the
filtered list of Disc_B (D6.13, P6.12), effort as rank (T12.3), certified-only data (I7, D12.1), the obstruction arms
(D9.8, C14.1) and Level 3 (D6.9).

Status tokens: **[K]** Lean-checked here (`proofs/phase8/ConeLemmas.lean`, core Lean 4.35.0, axioms propext only);
**[P]** proved in this note; **[E]** checked exactly by computation; **[M]** measured on stored certified data;
**[G]** a guess that a run must test. Literature status of every item: *new to this lab* until checked; related
known results are named in section 8.

## 1. Two cones in the repair menu

**Setting A (D6.3, D6.5).** Failed sequent A, Gamma, P |/= Q with checked countermodel (m-, a-); D = Diag_k(m-, a-);
candidates H_S = forall x (not AND S) for nonempty S in D, ordered by inclusion of S. (R1) sufficiency, (R2)
non-vacuity, (R3) nontriviality as in D6.3.

- **C1 [K] `ng_mono`.** S in S' implies H_S |= H_S': a smaller literal set is a stronger hypothesis.
- **C2 [K] `r1_stronger`, `r2_weaker`, `r3_weaker`.** (R1) is inherited by every stronger hypothesis; (R2) and (R3)
  are inherited by every weaker hypothesis *with the same witness model*.
- **C3 [K] `certified_convex`.** The certified set R1 and R2 and R3 is order-convex in the menu: if S1 in S in S2 and
  S1, S2 are certified, S is certified. So V(s) is described by two antichains: the maximal sufficient sets and the
  minimal non-vacuous, nontrivial sets.
- **C4 [K] `r1_fail_weaker`, `r2_fail_stronger`, `refuter_prunes`.** One certified failure decides a whole cone:
  a countermodel of the source sequent that satisfies H refutes (R1) for every hypothesis it satisfies (this is
  T6.4(iii) read as a set); a failed (R2) or (R3) is inherited by every stronger hypothesis.
- **C5 (certificate inheritance) [P].** After one certified repair S: moving up (weaker, a stronger theorem) needs
  only a new (R1) proof, the models for (R2), (R3) are reused; moving down needs only new models. Proof: C2.

The paper uses the first cone only (T6.4, the filter of D6.13). The second cone, convexity and inheritance are not
in the paper or in earlier lab notes (searched 2026-11-17: no mention of up-sets, convexity or borders).

**Setting B (the proof side of the Austin hunt).** Laws G: x = T ordered by instantiation: G >= L when L = G sigma.
- **C6 [K] `nontrivial_down`.** If G has a model with two distinct elements, so has every instance (same model).
- **C7 [K] `collapses_up`.** If an instance of G forces a one-point model, so does G.
- **C8 [K] `cone_disjoint`, `subst_subst`.** No instance of a certified nontrivial law collapses; the cones are closed
  under composition of substitutions.

So on the lattice above a law L: the certified failures "G collapses" (a proof G |- x = y) form an up-set Z; a
certified success for G settles L and every other instance of G. B is an instance of the same two-sided structure
as A: sufficiency (G |- L) is kept under strengthening, the existence of a nontrivial model under weakening.

**[M]** Stored one-step episodes of 2,188 non-target laws: 18,268 certified verdicts, 25,486 comparable pairs, 0
violations of C7. Lattice to depth 3 (`p8/lattice9.py`): 18,839 new nodes, 15,108 (80 %) labelled by C7 without a
checker call, 3,731 checked.

## 2. Effort of search with certified cones (E5)

**Protocol (cone search).** Menu A (finite poset), certified set V, certified failures Z (an up-set disjoint from
V; C4 or C7), undecided rest U. Draw a ~ q independently; a draw that was checked before, or that lies above a
checked element of Z, is skipped at no checker cost; every other draw is one checker call; stop at the first
element of V. Unparsable draws cost no checker call. Write Q = q(V) > 0 and D_a = q(Z n down(a)) for a in Z, where
down(a) = {b <= a} contains a.

**E5 [P][E].**

    E[calls | cones]  = 1 + sum_{a in U} q(a) / (q(a) + Q) + sum_{a in Z} q(a) / (Q + D_a)
    E[calls | points] = 1 + sum_{a not in V} q(a) / (q(a) + Q)        (memory of tried candidates, no inference)
    E[calls | none]   = 1 / Q                                          (T12.3(a): no memory)

*Proof.* Give every menu element a an independent exponential clock of rate q(a). The order of first rings has the
law of the order of first draws. The search stops when the first clock of V rings; that time is exponential of rate
Q. An element a of U is checked iff its clock rings before that: probability q(a)/(q(a)+Q). An element a of Z is
checked iff its clock rings before the clocks of V and of every b in Z with b < a. Indeed, if such a b rings first
among {a} u {b in Z: b < a} u V, then b is itself checked: anything that could have pruned b is in Z and below b,
hence below a, and would have rung earlier. So b is checked, it is in Z, and a is skipped. Conversely if a rings
first among these, nothing has pruned it. The probability is q(a)/(q(a) + q({b in Z: b < a}) + Q) = q(a)/(Q + D_a).
Add the final successful call. The middle formula is the case D_a = q(a). The last is the geometric law. QED

*Exact check* (`python -m p8.effort9 check`): on 200 random instances (subset lattices with 7 or 15 elements, random
up-set Z, random V, rational q with mass left for unparsable outputs) the closed forms for cones and for points
equal the recursion of the protocol over all sets of pruned elements as rational numbers: 400 of 400.
On a real proposer (frozen Qwen3-0.6B, 128 held-out states): simulated searches differ from E5 by +0.0037 calls on
average.

**Corollaries [P].**
1. *Chain of bounds.* 1 <= E[cones] <= E[points] <= 1/Q <= exp(CE(theta; s, a*)) for every a* in V. (D_a >= q(a);
   q(a)/(q(a)+Q) <= q(a)/Q and the sum over a not in V is at most (1-Q)/Q; last step T12.3(a).) E5 refines T12.3:
   certified mass bounds effort, and the certified failures tighten the bound by exactly the two sums.
2. *What a recorded obstruction is worth.* If the trace F (certified failures) is on record, its cone up(F) is
   skipped from the start. No element of up(F) lies below a live element of Z, so every D_a of a live element is
   unchanged and
   `E[calls | F on record] = E[calls] - sum_{a in up(F)} q(a) / (Q + D_a)`.
   The saved calls are a closed-form function of q. With point memory the saving is only sum_{a in F} q(a)/(Q+q(a)).
3. *Productive failures.* For b in Z,
   `dE/dq(b) = (Q + D_b - q(b)) / (Q + D_b)^2 - sum_{a in Z, a > b} q(a) / (Q + D_a)^2`.
   The second term is the effort saved on the collapsed elements above b. For a minimal b the derivative is negative
   iff `sum_{a in Z, a > b} q(a)/(Q + D_a)^2 > Q/(Q + q(b))^2`: then moving proposal mass ONTO the failure b lowers
   the expected number of checker calls. This is the paper's "productive failure" as an inequality: a failure is
   worth proposing when the proposer's mass in its cone outweighs its certified mass.
4. *Bottom-up order.* A deterministic enumeration that lists every element of Z after the elements of Z below it
   checks only the minimal elements of Z: calls <= 1 + |Min(Z)| + |U|.

## 3. The loss of the augmentation

Cost model of D9.1 (one budget): a checker call costs 1, a draw costs eps. Then

    C(q; s) = E5(q; s) + eps / q(V(s))            loss  l_cone(theta; s) = ln C(q_theta; s)

- eps -> infinity gives -ln q(V) (the certified-mass loss); for |V| = 1 this is the cross-entropy of T12.3.
- The loss is computed from certified artifacts only: the certified repairs V, the certified failures Z with their
  order, and the undecided nodes U as spent calls (no truth value is attached to them, P2.7). I7 holds.
- Gradient: through every menu probability. By corollary 3 it does what plain cross-entropy cannot: it leaves
  cone-protected failures alone, pushes mass off unprotected ones, and when the certified mass is small it moves
  mass to the specific failures whose cones are heavy.
- Implementation: `p8/conelora9.py`, the adapter scores the whole menu of a state in one batch.

**[G] to test (P3).** At equal states and steps the adapter trained with l_cone needs fewer expected checker calls on
held-out laws than the adapters trained with cross-entropy or with -ln q(V).

## 4. C14.1 as a sum of two terms

For one adapter and one search system, with q_a the proposal law under the input of arm a:

    ln E(q_none; no record) - ln E(q_act; F on record)
        = [ ln E(q_none; no record) - ln E(q_none; F on record) ]      I_filter >= 0, closed form by corollary 2
        + [ ln E(q_none; F on record) - ln E(q_act; F on record) ]     I_infer, either sign

I_filter is what the checker's cones give to any sound system that holds the record (the paper's P6.12 says the same
for the countermodel filter). I_infer is what the proposer adds by reading the failure. A system can pass C14.1 on
I_filter alone. So the routine C14.1 report has three rows: arms as systems, arms behind the same filter (this
isolates I_infer), and point memory.

## 5. Level 3: yield, ascent, coverage

- **Y1 [P] from C6, C8.** Yield of a certified artifact G on a law population pi: Y(G) = pi(down-cone of G). If
  G' >= G then Y(G') >= Y(G): generality can only add settled laws; validity can only be lost upwards (C7). The
  L3-optimal artifacts are the maximal elements of the certified set.
- **Y2 (certified ascent) [M].** After the first certified repair, keep generalising while the checker accepts. On
  the pool: 203 maximal artifacts settle 12.38 other laws each, the 284 first-level artifacts 8.85 (factor 1.40).
- **Y3 [P].** For a set of artifacts, the settled mass pi(union of down-cones) is a coverage function: monotone and
  submodular. With independent verdicts the adaptive greedy rule "propose the candidate with the largest
  P(certified) x marginal coverage" is within 1 - 1/e of the best policy (Golovin and Krause 2011); with cone
  dependence this is unproved.
- **Y4 [P].** Certified-only gradient of the yield: grad E_{G~q}[1_V(G) w(G)] = E_{G~q}[1_V(G) w(G) grad ln q(G)],
  w(G) the marginal coverage on a public dev sample. Artifacts whose cone is already settled get weight 0: novelty
  (CertNovel of D6.9) enters as a weight, and only certified samples carry gradient (I7).
- **[M] Dev transfer.** 284 first-level artifacts: 167 settle at least one other pool law; 132 other laws settled,
  88 of them laws whose own saturation did not end; in pool A (the population of the open list) 42 laws, 8 of them
  not saturating alone.

## 6. What the trace must contain

**S1 [P].** In cone search the set of free decisions after any history of certified verdicts depends on the history
only through Min(F), the minimal certified failures found. Every other recorded failure lies above one of them and
is implied by C4 or C7. So the trace given to the proposer can be the antichain Min(F): it is shorter and loses
nothing the checker certified.

## 7. Results so far (details and clock times in NOTEBOOK.md)

| id | statement | status |
|---|---|---|
| X1 | cone identity on stored verdicts: 0 violations in 25,486 pairs | [M] |
| X1 | 167 of 284 certified generalisations settle another dev law; mean 8.8 | [M] |
| X1 | automatic ledger check: 19 hard-tier and 31 ALPS-OPEN entries are instances of certified artifacts; ALPS's construction judge accepts all 50 | checker-accepted, proposer = fixed grammar, not the LoRA; novelty checks pending |
| P1 | E5 equals the protocol's recursion in 400 of 400 exact cases | [E] |
| P2 | depth-3 lattice: 80 % of new nodes labelled by cone inference; ascent factor 1.40; 24 laws reached only by depth | [M] |
| P3 | frozen base model: simulated search minus E5 = +0.0037 calls | [M] |

## 8. Related known results (literature status)

- Version spaces and boundary sets: Mitchell 1982. The two antichains of C3 are boundary sets of a version space
  whose examples are certified checker verdicts.
- Borders of theories and levelwise search: Mannila and Toivonen 1997 (the number of predicate evaluations of any
  complete search is at least the size of the border). Corollary 4 is the first-success analogue.
- Least general generalisation: Plotkin 1970 (already cited in D6.5).
- Counterexample-guided inductive synthesis: Solar-Lezama 2006 (cited in D6.5); with language models as proposers:
  arXiv 2309.16436, 2403.03997.
- Effort as inverse mass: Levin 1973, Orseau et al. 2018 (cited in T12.3); guessing moments: Arikan 1996,
  Sundaresan 2006.
- Size-biased order of first draws and exponential clocks: classical.
- Adaptive submodularity: Golovin and Krause 2011.
E5 with certified cones, the productive-failure inequality, the closed form of the filter term and the loss ln C
were not found in these sources in this form. They stay "new to this lab" until a fuller search is done.

## 9. Later results of the same night (statements; evidence and status in PHASE8_FINDINGS.md)

- **E6 (A6).** On a monotone chain of the menu a proposer that predicts the cut point with cross-entropy h bits finds
  the maximal certified element in at most h + 2 expected checker calls (alphabetic search), where T12.3 gives
  exp(h) for guessing.
- **Cover lemma and closure (A7).** Every proper generalisation of a law lies above an upper cover; if every upper
  cover collapses, the menu above the law is empty, and that is a certificate.
- **Exact certificate (A10).** A rule set that lowers the size, keeps variable counts and has joinable critical
  pairs is complete; its normal forms over two constants are a model with two elements. This is the certified
  artifact of the rewriting channel: it is exact, needs no prover, and passes to every law whose two sides have
  equal normal forms (the cone of section 1, taken through all rules of the system and not only through the law).
- **Price of a call (A14).** T12.3 counts calls: E N = 1/q(V). With arms of different prices c_i and independent
  success p_i, the order that minimises the expected cost to the first success is decreasing p_i / c_i (exchange two
  neighbours a, b: a first costs c_a + (1 - p_a) c_b, b first costs c_b + (1 - p_b) c_a, and the first is smaller iff
  p_a / c_a >= p_b / c_b). For the list of D6.13 this means: sort by q/c, not by q. The measurements of A13 are an
  instance: the one-step grammar has p near 0.97 and the highest price; the two-guess adapter has p near 0.42 and
  the lowest price per law once its training is spread over the fold.
- **The record on the rewriting channel (A13).** Every critical pair of a law's completion is a consequence of the
  law, so the obstruction is a function of the facts: O_act carries no information that O_facts lacks, and Delta_obs
  on this channel can only measure help with computation. Measured: no stable gap, and the record has a price (the
  failed completion). A16 names the one place found where the record is needed to STATE the repair.

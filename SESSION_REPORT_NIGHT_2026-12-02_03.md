# Session report: evening of 2026-12-02 to morning of 2026-12-03 (local machine; VMs for Lean only)

Provenance (rule A1): everything below is agent-derived (Claude, lab agent).

- Nothing is "Verified" in the sense of rule A2; no Lean certificate was produced tonight.
- Solver results are labelled as such.
- No result is called new before the record check and the Trace-Tree check of rule A7, and that check has not been
  run, because nothing tonight is a positive hit.
- Times are AKST, from `date`. Every item has a NOTEBOOK entry, with the prediction before the run and the outcome
  after it. The entries run from `lab/NOTEBOOK.md` 2026-12-02 18:43 to the end.
- The previous report, `SESSION_REPORT_NIGHT_2026-12-02.md`, covers the night before and ends at 2026-12-02 17:51.

## Bottom line

- **No order-five (tier-5) result.** None of the targets is settled:
  - the E20911/E25087 finite side;
  - E9663/E36487;
  - E23357/E23653.
- **What the night did produce:** several new exclusions (solver results, not Lean) and tools whose controls passed.
  - **E20911 finite side:**
    - No nontrivial model of order <= 20.
    - Order 21: 3 of 13 λ-types UNSAT so far ((5,5,5,5), (7,7,6), (8,7,5)); the run continues (see Results 2).
    - No affine-type model at any order below 128: orders 16, 27, 32, 64, 81 and 125 by the solver, the rest by the
      order bound or the earlier hand lemma. These are the circle loops of nonassociative F_p-algebras, which is
      exactly the affine case of the "minimal counterexample has primitive Mlt" theory.
    - **Three new families with 2-transitive multiplication groups** (sections 6-8 below):
      - multiplicative loops of semifields: none at orders 31, 63, 127;
      - projective semifield loops S*/F_p*: none at orders 13 (control), 31, 40, 57, 133 and 183. Orders 121 and 156
        are PARTIAL (open leaves remain; not re-run, since the family is empty at seven orders);
      - over GF(q): none at orders 21 (q = 4), 73 (q = 8), 85 (q = 4) and 91 (q = 9).
    - No model with a regular automorphism group on P\{e} for 6 <= m <= 45, for EVERY group of order m
      (orders 7-46). Abelian groups are excluded by a lemma, the nonabelian ones by the solver.
      - At 05:1x the group list was found to miss 42 nonabelian groups (30 of them of order 32).
      - A new complete group generator (`p9/smallgroups.py`; counts equal the known numbers for all orders 4-63)
        closed the gap: 89 more cases, all UNSAT.
      - m = 44 added (4 cases). From m = 46 the cases are OPEN at 600 s (about 10x per two steps), so they are left
        open.
    - Two orbits (section 11): none for |A| = 10..17 (orders 21-35), all groups of each order. Order 37 (|A| = 18)
      is beyond 3,600 s per case and was stopped.
  - **Infinite side of E9663 and E23357 (and their mirrors E36487 and E23653):** no model in these families:
    - subvarieties {T, E'} that saturate, for every E' of order <= 5: none;
    - residue-class-wise affine (RCWA) magmas on Z with modulus 2 and coefficients up to 5: none;
    - RCWA with modulus 3 and coefficients up to 3: E9663 complete, none. E23357 incomplete at 2,400 s, none in
      the part searched.
    - **NEW: translation-invariant RCWA magmas** x*y = x + f(y-x) (section 4 of the infinite side):
      - a hand lemma excludes every prime modulus for E9663/E36487, and prunes every modulus for all four laws;
      - GPU sweeps: none at moduli 2, 3 and 4 for all four laws (modulus 4: 9.9e10 candidates per law, each
        search complete). None at modulus 6 for E9663 and E23357, and none at modulus 8 for E9663 (2.8e11
        candidates). E23357 at modulus 8: running.
  - **NEW, finite sides of E23337, E17260, E23357:**
    - piecewise-affine translation-invariant magmas on Z/N: none for K = 2, N = 34..300, and none at K = 3,
      N = 33..66 for E23337 and E23357 (section 9);
    - translation-invariant magmas with ANY f: none for E23357 up to N = 48 (section 10);
    - **few distinct columns or rows** (section 12, new tool `p9/fewcol.py`). A hand lemma gives n <= c^2 for c
      distinct columns (or rows) in every finite model of E23337, E17260 and E23357. So the "few columns" end of each
      law is a finite family, now settled for small c:
      - **E23337: no finite model with <= 6 distinct columns, or with <= 6 distinct rows;**
      - **E17260: none with <= 6 columns, or <= 5 rows** (6 rows running);
      - **E23357: none with <= 6 columns, or <= 5 rows** (6 rows via the mirror law E23653: running). E23357 is open
        on both sides, so a model of any size would settle both.
  - **All twelve order-five laws: no linear or affine model x*y = ax + by (+c) over any ring, in any
    characteristic** (infinite side, item 5). Before tonight only characteristics 2, 3, 5, 7 and 0 had been checked.
  - Earlier in the evening:
    - E23357 has no model of size <= 12. Morning updates: **E23357 <= 14** (10:2x), **E23337 <= 13** (09:1x), and
      **E17260 <= 12** (n = 13 running); see Results 13-15.
    - E9663 has no continuous piecewise-linear model (hand proof);
    - two family lemmas (group words; the submagma lemma) showed that the group-word family is empty.
- **Midday (Results 16):** no Cayley-type model of E23357 on any group of order 14-35, 37 or 38 (order 36: 2 of 14
  groups UNKNOWN), nor of E23337 on any group of order 14-41 or 43-47. With a hand reduction lemma this excludes
  vertex-transitive models of those sizes (E23357: 15-35, 37, 38, 41, 43, 45-47). A size-15 E23357 model would have Aut = 1 or Z3. Coset enumeration found no finite
  quotient and was retired. A translation-invariant greedy on a free group (E23357 infinite side) runs without
  conflict: evidence only.
- **The two VMs are still running and cost about $1.06/h together. Please stop both** (see the last section).

## Results (all agent-derived; "solver result" = SAT solver or Prover9, not Lean)

### E20911 / E25087 finite side (open)

1. **Order bound.**
   - No nontrivial ★★-loop of order <= 20 (solver result, 23:11). Hence no nontrivial finite E20911 model of size
     <= 20. The tool is `p9/loopsat2.py`, mode P with symmetry breaking of C(λ), and cube-and-conquer.
   - The reduction "finite model ⟺ ★★-loop" is Prover9-checked (`runs9/loopsat2/p9chk/`).
2. **Order 21** (`runs9/loopsat2/n21.jsonl`, dynamic cube scheduler):
   - λ-type (5,5,5,5): UNSAT, 988 s.
   - λ-type (7,7,6): UNSAT, 9,498 s.
   - λ-type (8,7,5): UNSAT (old driver ~13,600 s, then the resumable driver 3,232 s on 9 workers; the closure check
     rebuilt the tree from the log: 1,412 UNSAT leaves, 58 splits, 0 open), 07:00.
   - 13 types in all. λ has no cycle of length 1-4, so the types are the partitions of 20 into parts >= 5.
   - **Driver change (06:06, NEW `runs9/loopsat2/order_cubes2.py`).**
     - Problem: the old driver kept its cube tree only in memory and fixed its worker count per type. So (8,7,5)
       was stuck on the 7 cores it got at its start; raising that meant losing 13,600 s of work.
     - The new driver rebuilds the open frontier exactly from the cube log. The rebuild reproduced the live
       driver's state to the cube: 856 UNSAT, 43 SPLIT, 302 open = 296 pending + 6 in flight. It reports UNSAT only
       if the rebuilt tree closes, and claim files let two instances share an order.
     - 9 workers went to (8,7,5) (closed 07:00, see above), then (8,6,6); 6 workers are on the 20-cycle (20,)
       [results at the final update].
3. **Affine family** (NEW: `p9/affstar.py` over F_2, `p9/affstarp.py` over any F_p).
   - **What it covers.** A minimal counterexample of order p^d whose multiplication group is primitive of affine
     type is the circle loop z·x = z + x + β(z,x) of a nonassociative F_p-algebra (report
     `runs9/night/E20911deep/REPORT.md` sec. 4). The report excluded p >= 2d+1 by hand. Its "NEXT (2)", a better
     encoding, had never been run.
   - **Derivation** (hand, any characteristic): ★★ ⟺ (I+R_{λz})(I+L_z)² = I and (I+L_z)² λz = -(2z + β(z,z)),
     with λz given by (I+R_z) λz = -z.
   - **Symmetry breaking: the λ-orbit basis split.** Follow the λ-orbit of e_1. Each new point is either the next
     basis vector (WLOG, because the stabiliser in GL(d,p) is transitive off the span) or a vector of the span. A
     leaf is reached when the basis is complete or after max_steps points. This is complete, and it gave
     600-10,000x speedups.
   - **Checks before any use:**
     - random-λ coverage test: 0 uncovered;
     - single-point equivalence of the encoding with brute force: 0 disagreements in 62,488 checks over F_2, F_3
       and F_5;
     - loop-mode positive control: SAT leaves decode to the assumed λ, 0 mismatches;
     - known-empty orders come out UNSAT: 9, 16, 25, 27.
   - **Results (solver results):**

     | Order | Field | Leaves | Wall time |
     |---|---|---|---|
     | 32 | F_2^5 | 2,198 (and 17,993 with a second partition) | 17 s |
     | 81 | F_3^4 | 16,716 | 404 s |
     | 125 | F_5^3 | 11,183 | 92 s |
     | 64 | F_2^6 | 64,297 | about 1.5 h, in two resumable runs |

     All leaves were UNSAT; the one leaf OPEN at 60 s in the first run was UNSAT in the resumed run. Without the
     split, order 32 was still OPEN after 2,967 s.
   - So every affine order below 128 is excluded.
   - The next orders (128, 243, 256, ...) need a stronger symmetry reduction. The leaf count and leaf cost both
     grow about 20x per dimension.
4. **Regular automorphism groups** (NEW `p9/regstar.py`).
   - No ★★-loop of order m+1 has a group of automorphisms acting regularly on P\{e}, for 6 <= m <= 40 and m = 42:
     224+ UNSAT cases, each under 100 s (m = 42: 40 cases).
   - **Coverage correction (05:1x).** The tool's group list (metacyclic groups, products with cyclic groups, named
     extras) was deduplicated by invariants. Measured against the known numbers of groups, it missed 3 nonabelian
     groups of order 16, 1 of 18, 1 of 24, 1 of 27, 30 of 32, 5 of 36 and 1 of 40.
     - NEW `p9/smallgroups.py`: semidirect products over all homomorphisms H -> Aut(N), central quotients and all
       cyclic extensions of index-2 subgroups, deduplicated by an exact isomorphism test. The class count equals the
       known number for every order 4-40.
     - The 42 missed groups give 89 cases (`runs9/regstar/gapfill.py`), all UNSAT in 51 s.
     - So the statement now holds for EVERY group of order m, 6 <= m <= 40. m = 42 was already complete (5 of 5
       nonabelian groups).
   - **Extension to m = 43..63** (`runs9/regstar/onebig.py`):
     - complete group lists (counts checked up to 63);
     - cases reduced by Aut(A) instead of conjugacy: 293 cases instead of 968 (lemma as for two orbits;
       self-test: in the control mode with models, SAT/UNSAT is constant on Aut(Q8)-orbits).
     - m = 44: 4 cases UNSAT (35-234 s). m = 41, 43 and 45 have no nonabelian group. So the result holds for EVERY
       group of order m, 6 <= m <= 45.
     - From m = 46 the cases are OPEN at 600 s: D23 alone takes > 600 s, against 59 s for D21 at m = 42. The run was
       stopped and m >= 46 is recorded as open.
   - For m > 64, the instances are OPEN at 300 s (0.7-2.4 M clauses). They are recorded as open, not as excluded.
5. **Symmetry breaking by lex-leader on row f1:** sound and near-complete, but no consistent speedup on order 19.
   Not adopted. The same holds for subloop-freeness clauses (NOTEBOOK 02:50): sound given the bound, but no
   measurable gain on order 19.
6. **Semifield loops** (NEW `p9/sfstar.py`).
   - **Family.** The multiplicative loop (S*, ·) of a semifield S = F_p^d (bilinear, identity, no zero divisors).
     Mlt <= GL(d,p), which for p = 2 is PSL(d,2) on PG(d-1,2): primitive and non-solvable.
   - **Reduction (hand).** p = 2 is forced: for p odd, u = -1 gives u·u = e, but in a ★★-loop u·u = λ²u ≠ e.
   - **Conditions.** L_z invertible, R_z λz = 1, R_{λz} L_z² = I, with the λ-orbit split from the affine tool.
   - **Checks:**
     - single-point validation, 24/24;
     - split coverage, 0 uncovered;
     - converse equivalence with brute force on random unital algebras: 0 disagreements in 16,200 checks;
     - a control at order 15 is UNSAT;
     - the whole-problem m1 control finds GF(32) and GF(64), and the loop control finds a proper semifield of
       order 32.
   - **Results (solver results):**

     | Order | Leaves | Time |
     |---|---|---|
     | 31 | 16,747 | 9 s (also UNSAT as one whole-problem run, 154 s) |
     | 63 | 52,690 | 128 s |
     | 127 | 60,743 | 764 s |

     All UNSAT.
7. **Projective semifield loops S*/F_p*** (NEW `p9/psfstar.py`).
   - **Family.** F_p central and P the loop on the points of PG(d-1,p), so Mlt <= PGL(d,p), 2-transitive. Here p may
     be odd.
   - **Conditions (hand).** A linear map that fixes every point is a scalar. So P is ★★ iff for every point there is
     w with R_w L_z² = I and w∘z ∈ F_p* e_0.
   - **Checks:**
     - an EXHAUSTIVE converse test over all 531,441 unital products at p = 3, d = 3: 432 positives, all accepted, 0
       of 3,000 negatives accepted;
     - split coverage at every target size, 0 uncovered;
     - controls: order 13 UNSAT, the m1 and loop controls SAT, and p = 2 agrees with sfstar.
   - **Results (solver results):**
     - order 31 (p,d = 5,3): UNSAT by the split and by an independent whole-problem run;
     - order 40 (3,4): UNSAT, both ways;
     - order 57 (7,3): UNSAT, both ways;
     - order 133 (11,3): UNSAT by the split;
     - order 183 (13,3): 19,152 of 19,153 leaves UNSAT; the last leaf, refined one λ-step further into 2,160
       sub-leaves, is UNSAT too. So order 183 is excluded.
   - `refine()` reproduces the split's own children on 7,856 leaves (0 mismatches).
   - Orders 121 (3,5) and 156 (5,4): PARTIAL. 156 has 15,673 leaves UNSAT and 8 OPEN at 120 s. The open leaves were
     not refined: the family is empty at seven orders, so the cores went to other targets.
8. **The same over GF(q)** (NEW `p9/gfq.py`, `p9/qsfstar.py`).
   - GF(q) tables come from an irreducible polynomial found by brute force; the field axioms are checked by brute
     force for q = 4, 8, 9, 16, 25 and 27.
   - **Checks:**
     - for prime q, identical CNFs to psfstar;
     - a sampled converse test over GF(4): 128 positives all accepted, 0 of 3,000 negatives, 269 planted solutions
       all correct;
     - coverage 0 uncovered;
     - star UNSAT at orders 5, 9 and 10, with m1 and loop SAT as expected.
   - **Order 21 (q = 4):** UNSAT, in 0 s by the split and 1.1 s whole. These loops are also covered by the order-21
     run.
   - Queued: 73 (q = 8), 91 (q = 9), 85 (q = 4, d = 4).

### Infinite side of E9663/E36487 and E23357/E23653 (open everywhere)

1. **Subvarieties that complete** (NEW `runs9/subvar/`).
   - Method: if {T, E'} has a convergent rewrite system, or Prover9 saturates with nothing deleted, then T has a
     nontrivial model.
   - Coverage: every E' of order <= 5, which is 45,783 identities per target (mirrors included). Knuth-Bendix ran
     in 770 s, and Prover9 then ran 2 s each on the 10,905 open theories.
   - Result: **no saturation for any target.** Every E' either collapses the theory or diverges.
2. **Residue-class-wise affine magmas on Z** (NEW `p9/gpu_rcwa.py`, `p9/gpu_rcwa_bfs.py`, GPU).
   - The family: x*y = (α x + β y + γ)/K on each residue cell mod K. It is closed under the mirror.
   - Proofs of hits are complete: on residue classes mod K^(depth+1) both sides are affine.
   - Controls: the brute-force and pruned searches return identical solution sets, and sampled solutions are proved.
   - K = 2, |α|, |β|, |γ| <= 5 (1.8e11 candidates per law): **no model for E9663 or E23357.**
   - K = 3, R = 3: E9663 complete (5.2e18 candidates, pruned on the GPU in 628 s), no model. E23357 incomplete at
     its 2,400 s limit, with no full survivor in the part searched.
   - Slope bound (found as the root cause of two empty runs): the law needs x-slope 1, so R/K must exceed about
     0.75 (E23357) or 0.82 (E9663). Runs below that are now refused.
3. Earlier in the evening (NOTEBOOK 19:34-00:39):
   - E9663 has no continuous PL model (hand proof).
   - Group-word models are excluded by two lemmas, among them the 2-line submagma lemma. The GPU group-word runs
     only confirmed this; part of that compute was futile, as the NOTEBOOK records.
   - E23357 explicit-model attempts:
     - The greedy model is schedule-dependent.
     - A rule P without its Meet condition was found unsound.
     - The line is paused, with the analysis kept.
   - No linear model x*y = ax + by of E23357 over any ring (hand lemma: b³ = 0 and a²b + ba = 1 make a injective;
     then ker b = 0, so V = 0).
5. **Linear models closed in every characteristic** (NEW `runs9/nclin/badprimes.py`, 06:00).
   - The gap: p9.nclin (12-01) had decided the universal linear model x*y = ax + by only over F_2, F_3, F_5, F_7 and
     Q. A model in characteristic p >= 11, for example a finite one over F_11, was never excluded.
   - The fix rests on a mirror argument. The Q completion is rerun while recording every coefficient it produces or
     inverts. For a prime p that divides none of them, the F_p completion takes the same steps, so it also ends in
     "1 in the ideal". Only the remaining "bad" primes are decided directly.
   - Result: **all twelve order-five laws have no linear or affine model over any ring, in any characteristic.**
     - E23337's bad primes, up to 5,717, are all ONE.
     - E23354 and E23653 follow by duality.
     - The other laws need only F_2.
4. **Translation-invariant RCWA magmas** (NEW `p9/tirwca.py`, GPU).
   - **Family.** x*y = x + f(y - x) with f(Kq + r) = a_r q + c_r. Each law becomes a 2-variable functional equation
     (hand reductions). The family has K parameter pairs instead of K² cells, so moduli up to 8 and slopes up to 3x
     are searchable. It is closed under the mirror.
   - **Checks:**
     - the reductions agree with direct evaluation of the original laws, 0 disagreements in 2,000,000 points;
     - a planted modulus-4 involution of a control law is PROVED;
     - near misses are rejected;
     - the control search finds all 8 expected models.
   - **Hand lemma (NOTEBOOK 03:24, corrected 03:29).** In any model, gcd(a_r, K) > 1 for every residue r. The reason:
     a residue with gcd(a_r, K) = 1 makes f take infinitely many values on a set where the law forces it to be
     constant (E23357), or gives a point infinitely many preimages (E9663).
     - For E9663/E36487, whose finite models are trivial, all-integral slopes would give a finite quotient. So **no
       prime modulus works.**
     - For E23357/E23653 (finite side open), all-integral slopes would instead give finite models on Z/N.
   - **Sweeps:** moduli 2 and 3, all four laws, |a|, |c| up to 60 and 24: no candidate survives 64 test points.
     Modulus 4 with the lemma's pruning (|a|, |c| ≤ 16, 9.9e10 candidates per law): none for E9663, E23357,
     E36487 and E23653, each search complete.
   - **Modulus 6** (|a| ≤ 6, |c| ≤ 3, 6.3e10 candidates): none for E9663 and E23357, both complete.
   - **Modulus 8** (|a| ≤ 8, |c| ≤ 1, 2.8e11 candidates): none for E9663, complete in 3,275 s. E23357 at modulus 8:
     running [final update].

### Finite sides of E23337, E17260, E23357, E20911, E13102 (and mirrors)

9. **Piecewise-affine translation-invariant magmas on Z/N** (NEW `p9/tipa.py`, GPU).
   - **Family.** x*y = x + f(y - x) mod N with f(t) = m_r t + d_r on t ≡ r mod K. It is closed under the mirror.
     p9.tisat (2026-12-01) searched all f only up to |G| ~ 32.
   - **Evaluation.** Directly on the law's term tree. Survivors are checked on all N² pairs, then on the full table
     (all N³ triples) on the CPU.
   - **Controls:** a control law gives the 14 expected models (K = 1, N = 13) and 50+ at K = 2. The alarm law E9663
     stays empty.
   - **Sweeps:**
     - K = 2, N = 34..200: E23337, E17260 and E23357 have no model (0 survivors at every N).
     - **Two of the five targets turned out to be empty by necessity** (found while queueing K = 3). In ANY
       translation-invariant magma squaring is x ↦ x + f(0), a bijection. Finite E17260 models need non-injective
       squaring, and finite E20911 models have constant squaring.
     - So `p9/tipa.py` now refuses E17260 and E20911, and the queue runs E23337 and E23357 only.
     - **K = 3, N = 33..66: none for E23337 and E23357. K = 2, N = 202..300: none for E23337 or E23357** (50
       instances each).
10. **All translation-invariant models on Z/N (any f), strengthened** (NEW `p9/tisat2.py`).
    - **Coverage before tonight.** p9.semireg (2026-12-02, one orbit, no fixed point) had already decided this
      family: E23357 has no TI model on Z/N for N ≤ 40, and E23337 none for N ≤ 41. At 04:11 I wrongly called this a
      gap, from reading only the 2026-12-01 files; corrected at 04:16 in the NOTEBOOK.
    - **Changes in the new tool:**
      - symmetry breaking by the unit group: f(0) = gcd(f(0), N) WLOG;
      - the E23357 lemmas f(t) ≠ 0 and f(t) ≠ t as unit clauses;
      - CaDiCaL with cubes on f(0);
      - an independent full-table check of any model.
    - **Controls passed:** a control law SAT (verified table); E9663 UNSAT at 9, 12 and 16; E23337/E23357 UNSAT at
      12, 16 and 23, agreeing with p9.semireg (an independent encoding).
    - **Runs on new ground only:**
      - **E23357, N = 41..48: all UNSAT** (149-2,590 s). So E23357 has no translation-invariant model on Z/N for
        N <= 48.
      - E23337 at N = 42 ran 4,789 s without a result and was stopped. Root cause: its encoding lacked the law
        lemmas that E23357's had. But f(t) != 0 and f(t) != t follow for E23337 too: Theorem F plus "no idempotent in
        a TI model". The units were added and the controls passed, but they gave only 1.2x (N = 24: 133 -> 112 s), so
        N >= 42 stays out of reach and was not relaunched.

### E20911 finite side, continued

11. **Two-orbit automorphism groups** (NEW `p9/regstar2.py`).
    - **Family.** ★★-loops with a group A of automorphisms acting semiregularly with two orbits on P\{e}, so the order
      is 2|A| + 1. The table is determined by two rows.
    - **WLOG reductions** for λ (which commutes with A): λ keeps or swaps the two orbits, the parameters are reduced
      to class representatives, and λ-cycles of length ≤ 4 are excluded. Abelian A is included; the one-orbit tool
      had to exclude abelian groups by a lemma.
    - **Controls passed:**
      - μ-mode positives on Z_5, Z_7, Z_11 and Z_13 (both orbit cases) are SAT, and the decoded tables are checked;
      - the swap normalisation keeps the positives SAT;
      - negatives: 114 cases at orders 5-19, all UNSAT, as the exhaustive bound requires.
    - **Run:** |A| = 10..18 (orders 21-37). |A| = 10..15 complete: all UNSAT (465 cases). At |A| = 16 the 150 s
      budget proved too small, so |A| = 16..18 was restarted at 600 s per case. At |A| = 17 the cost jumped to about
      480 s per case, with the first OPEN at 600 s.
    - **Two root causes, two system changes (05:0x):**
      - **Duplicate cases.** The old WLOG used only relabellings that commute with A. Automorphisms of A normalise
        the action, and they map case (s, l0, l1) to (s, φ l0, φ l1) (hand lemma). One case per Aut(A) x swap orbit
        suffices: Z17 drops from 152 cases to 10, and |A| = 16..18 from 570 to 106.
        - Check: in the control mode with known models, SAT/UNSAT is constant on all 35 orbits (9 SAT cases).
      - **Missing groups.** The group list came from a family list deduplicated by invariants. It silently missed 3
        of the 14 groups of order 16 (Q8 x C2 clashes with Z4 x| Z4 on element orders; SmallGroup(16,3) and (16,13)
        were never built) and 1 of the 5 groups of order 18.
        - Fixed: an exact isomorphism test, the 4 groups added, and the group count asserted against the known
          number for every order.
        - The 4 new orbits at |A| = 16 are UNSAT, so |A| = 16 is complete for all 14 groups.
    - **|A| = 17 (order 35): complete, all 10 orbits UNSAT** (90-1,683 s; the hardest is Z17 (1,1), which had been
      OPEN at 600 s before the reduction). So no two-orbit model of order 35.
    - |A| = 18 (order 37): 40 orbit representatives. The first case to finish, Z3xZ6 (1,1), was OPEN at 3,603 s,
      and the other five were past 1,800 s. Cost per case is order 23 0.1 s, order 33 about 50 s (Z16) and order 35
      90-1,700 s, so about 10x per step. **Stopped at 06:09**: the remaining 34 orbits would have spent ~5.7 h of 6
      cores to end mostly OPEN. Their cores went to order 21.

### Finite sides of E23337, E17260 and E23357, continued

12. **Few distinct columns or rows** (NEW `p9/fewcol.py`).
    - **Lemma (hand).** All three laws let x be recovered from two column classes:
      - E23337 and E17260 have rectangle form x = A(x,y) * B(x,z). There U_x = {A(x,y)} depends only on the column of
        x, and V_x = {B(x,z)} only on the row of x. So x -> (column of x, column of B(x,z0)) is injective.
      - For E23357, x -> (column of x, column of x*(y0*z0)) is injective.
      - Hence n <= c^2 for c distinct columns; the same argument with rows gives n <= r^2.
      - Earlier coverage (12-01): E23337 has no model with <= 4 columns or <= 4 rows (any size), and with 5 columns
        only up to n = 10.
    - **Encoding:** CaDiCaL, class maps with canonical labels, O(n^3 c) clause families. It adds machine-proved
      lemmas: E23337 Theorem F (cases A and B), E17260 "no idempotent", E23357 Lemmas I and L.
    - **Validation:**
      - self-test, with random tables fixed: the derived U/V sets match brute force in 3,876 exact checks, 0 bad;
      - controls: rectangular bands SAT and verified; all three laws UNSAT at n = 9-10, as known.
    - **Within-block symmetry break (sb2, NEW).** Inside one column block the sets KX[x] (column classes of V_x) are
      pairwise disjoint and nonempty, by the same lemma. So the elements of a block can be sorted by min KX[x].
      - Self-tested: KX exact against brute force, and the ordering clauses accept exactly the sorted tables; 835
        checks, 0 bad.
      - Effect: E23337 case A runs 17-27x faster (n = 18: 215 s -> 8 s). For E23357 (variant with y0 = 0 fixed)
        there is no gain; its cost grows smoothly, not by symmetric copies.
    - **Mirror law for rows (NEW).** A model of E23357 with <= c ROWS is the transpose of a model of the dual law
      E23653 with <= c COLUMNS, and column mode is ~8x faster than row mode. So `fewcol` got an E23653 column
      encoding (membership self-test 6,060 checks, 0 bad; control UNSAT at n = 9).
    - **Results** (solver results; all UNSAT; n from just above the exhaustive bound up to c^2):

      | law | columns | rows |
      |---|---|---|
      | E23337 (cases A and B) | c <= 6: none | c <= 6: none |
      | E17260 | c <= 6: none | c <= 5: none (c = 6: n = 12 UNSAT in 1,043 s, then OPEN at 1,800 s; stopped) |
      | E23357 | c <= 6: none | c <= 6: none (c = 6 via the mirror E23653 in column mode, n = 13-36: 24 UNSAT, 5,635 s; 07:38) |

      - The E23357 c = 6 runs at 600 s hit OPEN at n = 31 and 32. The cost curve (n = 29: 444 s, about 1.15x per step)
        showed the budget was too small. So n = 31..36 were restarted at 3,600 s rather than retried at 600 s: all six
        UNSAT in 700-830 s each.

13. **Exhaustive search for SMALLEST models with complete symmetry breaking** (NEW `p9/gen1sat.py`, 06:4x-07:0x).
    - **Root cause of the old size wall.** The generic ladders (fmsat, magsat) broke symmetry only on row 0 or on the
      squaring orbit of 0, so their cost grew ~40x per size. E23357 n = 12 took 2,977 s on 7 workers; E23337 n = 12
      was estimated at ~45 h; E17260 n = 12 diverged.
    - **Lemma (hand).** Once "no nontrivial model of size < n" is proved, every proper submagma of a size-n model is
      trivial, i.e. a single idempotent. So the model is GENERATED BY EACH non-idempotent element.
    - **Canonical form.**
      - The generator is element 0; pairs are taken in the order (max(i,j), i, j).
      - Value v appears only after v - 1 (precedence), and label k appears at a pair below k (generation).
      - Each (isomorphism class, generator orbit) has exactly one canonical table, against up to (n-1)! copies before.
      - Cubes are canonical prefixes, run on the dynamic scheduler.
    - **Sound lemmas as units:**
      - E23357 Lemmas I and L, plus NEW "no row is onto": if L_x were onto, then L_b with b = (x*x)*x would be
        constant x, which gives a left fixed point;
      - E23337 Theorem F (every model);
      - E17260 (ID), (G) "no square in Im g", (NR) "C_x and G_x disjoint", (SQ) "squaring not onto" (finite
        models; Twee c10/c11/c7, Theorem R).
    - **Validation:**
      - 400 brute-force comparisons at n = 2, 3, and 18 comparisons at n = 4, 5 against the SAT enumeration without
        symmetry breaking;
      - lemma clauses on 18,000 random tables;
      - the E17260 lemma set was checked against an independent z3 encoding: unsat at n = 4, 5 and sat at 6; 400
        solver tables at n = 6, 7 all satisfy the Python predicate;
      - derived-identity encoder: 144 comparisons.
    - **Speed** (same answers as the old ladders where both exist):
      - E23357: n = 11 in 107 cube-s (old ~500 core-s); **n = 12 UNSAT in 202 s wall, 586 cube-s (old ~20,800
        core-s, so 35x)**. Growth per size x5.5, against x41 before.
      - E23337: n = 11 in 170 cube-s, against 4,082 s on 7 workers before (~160x).
    - **New ground (solver results; 08:2x 12-03):**
      - **E23357 (and E23653): no nontrivial model of size <= 13.** n = 13 UNSAT in 2,547 s wall, 7,501 cube-s
        (3 workers). n = 14 is running (section 14).
      - **E23337 (and E23354): no nontrivial finite model of size <= 12.** n = 12 UNSAT in 2,903 s, 8,678 cube-s.
        Re-verified with the independent projected encoding in 300 cube-s (section 14). n = 13 is running.
      - **E17260 (and E28740): no nontrivial finite model of size <= 12.** n = 12 UNSAT in 938 s wall, 13,140 cubes,
        2,806 cube-s (v3 with gen-sqper, below). n = 13 is running (~10 h on 3 workers).
      - Previous bounds: E23357 <= 12 (this evening), E23337 and E17260 <= 11.
    - **WLOG generator on a squaring cycle (`--gen-sqper`, NEW 07:1x).** For a law without idempotents (E17260,
      E23357), every element of a smallest model generates. So a periodic point of x -> x*x can be relabelled 0.
      - Brute-force cross-check: 69 comparisons at n = 4-6 (12 with models), 0 bad.
      - Gain at n = 11: E17260 **17x** (1,202 -> 69.6 cube-s), E23357 1.43x.
      - A refinement, "generator of MINIMAL squaring period", was sound and tested but gave no gain.
    - **Prover9-proved onto lemmas** (`runs9/gen1/p9chk/`):
      - no row is onto: E23357, E23337 (131 steps), E17260;
      - no column is onto: E23337;
      - z*(e*z) = e for an idempotent e of E23337.
      - The E23337 row and column lemmas slowed its search (0.66x), so they are not used.
    - **Cube coverage: PASSED (08:47).** The test checks that the cube tree (children()) loses no solution: 14 laws
      with models, n = 4-6, 7 lemma sets, depths 2/4/7 plus random splits.
      - 614 coverage tests, 157 with solutions, 0 mismatches; 182 oversized cases were skipped and counted.
      - children() is identical in every production version, so the bounds do not depend on an untested cube tree.
      - The first version of the test hit its time cap with no verdict: it built one solver per cube and printed only
        at the end. The third version uses one incremental solver per case and prints progress.
    - **Incident** (see Corrections): the first n = 13 start crash-looped because the module was being edited.
      System changes: production runs use frozen copies (`runs9/gen1/gen1sat_v1.py`, `_v2.py`), worker-init failures
      abort the run, and a dry build runs first.

14. **Projected law encoding (`gen1sat --proj`, NEW 08:0x) — the night's biggest speedup on the ladders.**
    - **Root cause of the remaining cost.** The plain encoding writes the law clause for every assignment of ALL
      variables and every pair of values: n^5 clauses (534,829 for E23357 at n = 12).
    - In the rectangle form x = A*B, a variable that occurs on one side only ranges independently. So the law is:
      for all x (and the shared variables), all p in Im A and all q in Im B, p*q = x.
    - **Encoding.**
      - Each subterm gets "image" literals ("some choice of the variables used only inside it gives v").
      - They are forward-defined and used only negatively, so the encoding is equisatisfiable per cube with the plain
        one.
      - Clauses at n = 12: E23357 534,829 -> 82,093; E17260 306,733 -> 61,501; E23337 306,733 -> 44,077.
    - **Validation:**
      - self-test, 1,200 brute-force comparisons;
      - canonical model sets with and without proj, n = 4, 5: 64 comparisons;
      - EVERY variable pattern over {x, y, z} of the three target shapes, at n = 3, 4: 2,135 comparisons, 786 of
        them with models, 0 mismatches.
    - **Speed, cube-s, plain -> proj:**

      | law | n = 11 | n = 12 |
      |---|---|---|
      | E23337 | 170 -> 14.2 (12x) | **8,678 -> 300 (29x)** |
      | E23357 | 55.7 -> 12.7 (4.4x) | 305 -> 117 (2.6x) |
      | E17260 | 69.6 -> 70.3 (1.0x) | 2,806 -> 2,583 (1.09x; 1.41x on the hardest cubes) |
      | E17260 + `--e17260p` (its lemma block on the same image literals) | 70.3 -> 31.3 (2.2x) | 1.37x on the 9 hardest cubes |

    - **Re-verified with proj** (an encoding independent of the one behind each bound): E23337, E23357 and E17260
      n = 12 are all UNSAT. **All three n = 12 bounds hold under two independent law encodings.**
    - **Deployed (frozen `runs9/gen1/gen1sat_v5.py`):**
      - E23357 n = 14, resumed from the stopped plain run's 33 closed cubes. Resuming across encodings is valid:
        same lemmas, and both encodings are exact.
      - E23337 n = 13, 14 fresh.
    - **E17260 n = 13** runs on frozen v6 (proj + e17260p; e17260p was checked against the lemma predicate on 8,188
      random tables, 0 disagreements).
    - **Tested and NOT used:**
      - "lex-leader" generator choice (if the generator's table starts all-new, every candidate's does): no gain at
        n = 11 or on the 20 hardest E23337 n = 12 cubes;
      - deeper cubing of the hard cubes: the same total work (111.9 / 122.1 / 104.7 s for depth +0/+1/+2), so the
        hardness is intrinsic to the "free-like" region (66-88 % of the cost), not a splitting artifact;
      - Prover9-mined forbidden configurations for E23357 (33 proved, reduced to 8 non-redundant): 1.43x at n = 11
        but 1.17x at n = 12;
      - the E23337 row/column/idempotent lemmas on top of proj: within noise;
      - the E17260 lemma block dropped in favour of proj: far slower.
      - The miner's run on E23337 was stopped. Almost every configuration ends SOS_EMPTY, because E23337 has infinite
        models, so all-model reasoning cannot forbid them.


15. **Late morning (09:00-10:40): new bounds, a refuted model, two new search axes.**
    - **New bounds (gen1sat, solver results):**
      - **E23337/E23354: no nontrivial finite model of size <= 13.** About 1M cube-s on proj.
      - **E23357/E23653: none of size <= 14.** 47,122 cube-s; the 15,000-80,000 prediction held.
      - The ladders were then stopped on purpose. Each further size costs about 10x (n = 15 would take about 1 day on
        6 workers).
    - **New Prover9 lemmas (all models):**
      - E23357: no right translation is injective (84 steps) or onto (206 steps);
      - E17260: no left translation is injective (37 steps).

      Neither speeds up the hard cubes (measured), and neither does rectdisj.
    - **E23357 infinite side: an explicit free-algebra model was proposed, then REFUTED (honest record).**
      - A two-rule normal form (RA/RB) passed about 14M sampled test triples.
      - An exhaustive check of all small terms then found L1 failing at 6 leaves.
      - **Root cause:** the tests sampled and never enumerated small terms exhaustively.
      - **System change:** `runs9/e23357x/exhaust.py` checks all normal terms up to L leaves over 1-2 generators. It
        exposes two more rule families, C (reduced decoder) and B' (decoding needs a search).
      - Congruence closure, which merges instead of reporting conflicts, found no collapse up to 20,000 classes. The
        free algebra looks nearly free, so E23357 is plausibly non-trivial, but there is no proof.
    - **New axis 1: coset enumeration of 1-relation quotients** (`runs9/tc/tcmag.py`, GPU). It searches by
      description length, not by size.
      - Controls on x = y*(x*y) passed.
      - All 2,080 relations of <= 6 leaves for E23357, E23337, E17260 and E20911: every relation either forces
        triviality or grows past 400 classes, so there is no finite 1-relation quotient.
      - Power-orbit relations f^i(g) = f^j(g) (j <= 24) are running.
    - **New axis 2: Cayley-type models a*b = a.f(a^-1 b) on EVERY group of order 14-63** (`runs9/cayley`, projected
      O(n^3) CNF).
      - Self-test: equal to brute force on 98 group/law cases.
      - Before this, only cyclic groups and abelian groups of order <= 8 had been searched for E23337/E23357.
      - Running.
    - **Side fact:** E17260's law alone is a complete rewriting system with two rules (Prover9, no limits), so its
      free algebra is explicit. This is known in the lab since 12-01.

16. **Midday (10:40-13:00): Cayley-type models on every small group, a reduction lemma, orbit families, a new
    infinite-side family.**
    - **Coset enumeration, outcome (`runs9/tc`).** No finite quotient anywhere:
      - power-orbit relations f^i(g) = f^j(g) for f in {s, l, r, q, p}, j <= 24 (1,500 per law): E23357 47 COLLAPSE
        / 1,453 BIG; E23337 53 / 1,447; E17260 and E20911 likewise (E20911 86 / 1,414);
      - the same through the multi-identity enumerator for the subvariety survivors (`tcsub.py`): E23357 209 / 1,551,
        E23337 192 / 1,568, E17260 7 / 213.
      - The axis is retired: every relation either forces triviality or grows past 400 classes.
    - **Cayley-type models a*b = a.f(a^-1 b) on EVERY group of order 14-63** (`runs9/cayley`, solver results):
      - **E23357: none on any group of order 14-35, 37, 38, 41, 43, 45, 46, 47.** Order 36: 12 of 14 groups UNSAT,
        2 UNKNOWN at 900 s. Partial: 39 (1 of 2), 40 (8 of 14), 42 (1 of 6), 44 (3 of 4), 48 (3 of 52); the rest
        UNKNOWN. (CORRECTED at 13:4x: an earlier version of this line said "14-38, all complete"; see Corrections.)
      - **E23337: none on any group of order 14-41 or 43-47.** Order 42: 5 of 6 (M(7,6,2,0) UNKNOWN at 900 s).
        Order 48: 8 of 52 UNSAT, 10 UNKNOWN.
      - The sweep was stopped at 13:3x: from order 39 on, most E23357 cases were UNKNOWN at 900 s.
      - The encoder went through five versions in three hours; each change came from a measured root cause (see
        Corrections). v6 adds an automorphism chain (f(e) minimal in its Aut-orbit, then f(t1) minimal under
        Stab(t1), ...) with a node budget, and is 10-130x faster than v1.
    - **Reduction lemma (hand, agent-derived, not Lean).** Let M be a finite model of E23357 or E23337 and G <= Aut(M)
      transitive with H = G_x0. Then p = x0*x0 satisfies G_p = H and p != x0, and Fix(H) is a submagma on which
      N_G(H)/H acts regularly: a Cayley-type submodel of size >= 2, and its size [N_G(H):H] divides n. So a
      vertex-transitive model of size n needs a Cayley model of some order d | n with d above the size bound. By the
      sweep above: **E23357 has no vertex-transitive model of size 15-35, 37, 38, 41, 43, 45, 46 or 47; E23337 none of
      size <= 41 or 43-47.** A smallest model has a
      semiregular automorphism group (it is generated by each of its elements).
    - **Two orbits, then K orbits** (`runs9/cayley2o`). M = G x {0..K-1} with G acting semiregularly, symmetry broken
      by a gauge per orbit, value precedence on orbit labels and Aut(G) chains. Isomorphism classes with and without
      the break are identical on 111 small cases; SAT status on 185 more.
      - E23357, two orbits: none for every group of order 8-11 (n = 16-22). From order 12 (n = 24) every case was
        UNKNOWN at 900 s, so the sweep was stopped at 12:38.
      - **E23357 at size 15** (a size-15 model would be a smallest model, so Aut(M) is semiregular): Z15 regular is
        excluded by the Cayley sweep, **Z5 with 3 orbits is UNSAT (75 s)**, Z3 with 5 orbits is UNKNOWN at 300 s. So a
        size-15 model has Aut = 1 or Z3.
    - **Subvariety ladders** (finite models of T + E' with E' = (x*x)*(x*x) = x, starting above T's own bound):
      E23357 + E': none of size <= 17 (n = 18 running since 10:55); E23337 + E': none of size <= 14 (n = 15 running).
      E23337 + x*x = y*y is trivial (Prover9, 186 steps).
    - **NEW infinite-side family: translation-invariant models on a FREE group** (`runs9/tifree`). On any group,
      x*y = x f(x^-1 y) satisfies E23357 iff f(c(u) v) = c(u) for all u and v in f(u^-1 Im f), with
      c(u) = f(f(u)^-1)^-1 f(u)^-1 u (checked against the law on 34,110 random pairs, 0 mismatches).
      - Prover9 (240 s) finds no proof that such models are trivial.
      - A greedy construction with fresh generators runs without conflict to 4,333 points and 2,196 forced values.
        This is evidence, not a proof. The forced values do not stay in the simple "fresh atom" pattern (84 of 979
        tested V-set elements are composite), so a proof would need the same kind of case analysis that stalled the
        E9663 campaign. Not pursued further today.
    - **Order 21 (E20911):** a second instance (3 workers, many-cycle types first) took the two-orbit sweep's cores at
      12:38; the first (6 workers) is on the 20-cycle type (1,003 cubes UNSAT, 403 pending).

## Corrections and incidents (root cause → system change)

- **A coverage overclaim of mine (Cayley sweep, found 13:4x).** I reported "E23357: none on any group of order 14-38
  (all 24 orders complete)". My own count said 24 complete orders, but 14-38 has 25 orders: order 36 had 2 of 14
  groups UNKNOWN. I had read the first and last complete order as a range.
  - Corrected in the bottom line and in Results 16; the vertex-transitive bound changes from "> 38" to "none of size
    15-35, 37, 38, ...".
  - Change: coverage is now printed as an explicit list per order (UNSAT/groups, UNKNOWN), never as (min, max).
- **The Cayley encoder, five root causes in a row (11:0x-11:4x).**
  - v1 hung: `Solver.interrupt()` does not stop CaDiCaL in this pysat build (a memory note said so; I did not apply
    it). Change: conflict-budget chunks with a wall clock (v2).
  - My timing prediction came from abelian groups only; nonabelian E23357 cases are 5-15x harder.
  - v4 died with MemoryError and its pool hung while pickling. The first suspect (an uncapped automorphism list) was
    capped in v5, but v5 failed the same way. The real cause was the symmetry chain built as a recursive tree: more
    than 200,000 nodes for every group of order 48, up to 1e8 possible. Change: breadth-first chain with a node budget
    (v6). Lesson: resource-test on the LARGEST instances before a launch, not on a sample.
- **A sweep reordered (12:1x).** E23337 order 48 gave UNKNOWN for 13 of the first 19 nonabelian groups. E23357, the
  law that is open on both sides, now runs first.
- **A crash-loop from editing a module under a running chain (06:55-06:59).**
  - The E23357 ladder started n = 13 while p9/gen1sat.py was half-refactored. Every worker died in its initializer
    (NameError), and multiprocessing respawned them endlessly, writing 19 MB of tracebacks in 4 minutes.
  - No other process was affected and memory was flat. Stopped by hand: script, then driver.
  - Changes:
    - production chains run frozen copies of the tool;
    - an initializer failure is caught and turned into a task error, so the driver terminates the pool. Tested: a
      worker MemoryError ends the run in seconds;
    - a dry build runs before the pool starts.
- **Orphaned workers when a resumable driver is stopped (07:03).** The order-21 pool initializer (p9.loopsat2) set no
  parent-death signal, so stopping the driver for a rebalance left 9 workers; they were killed by PID.
  order_cubes2.py now wraps the initializer with PR_SET_PDEATHSIG.
- **A stop decided on stale timings (06:11).** I stopped the few-column queue because E17260 col 6 had reached 574 s
  at n = 17 against a 600 s budget. The newest results (n = 28-30: 104-154 s) showed the curve had already turned
  down.
  - Loss: the 3 instances in flight (at most ~150 s each). The queue continued at once as `queue3.sh` with 1,800 s.
  - Rule: re-read the newest results right before any stop decision.
- **The order-21 driver could not be resumed.** It kept the cube tree in memory, so its worker count could not be
  raised without losing a 13,600 s type.
  - Change: `order_cubes2.py` rebuilds the frontier from the cube log, validated to the cube against the live
    driver, and supports several instances via claim files.
- **Budgets below measured cost curves** (E23357 6 columns at 600 s: n = 31, 32 OPEN; one-orbit m >= 46 and two-orbit
  m = 18 beyond 600 s / 3,600 s).
  - Each was stopped as soon as the curve showed it, not retried. E23357 n = 31..36 was rerun at 3,600 s, all
    UNSAT in 700-830 s.
  - The other two families were recorded as open beyond their limits.

- **Group-coverage overclaim** (found 05:1x while adding the Aut(A) reduction to the two-orbit tool).
  - The bottom line said "no regular automorphism group for 6 <= m <= 40". The tool covered only the groups its
    family list built, and that list was deduplicated by INVARIANTS. Q8 x C2 has the same element orders as
    Z4 x| Z4, so it was dropped. Groups that are neither metacyclic nor such products were never built: 30 of the 44
    nonabelian groups of order 32 were missing.
  - Change:
    - an exact isomorphism test and a count assertion against the known number of groups (two-orbit tool);
    - a complete small-group generator (`p9/smallgroups.py`);
    - the 42 missed groups were run (all UNSAT), so the statement is now true as written for 6 <= m <= 40.
  - The same check now guards every group-family claim.

- **An exponential case enumeration with no memory cap** (affine split, ~01:30).
  - It reached 19 GB RSS before I killed it. No harm was done: 45 GB stayed available.
  - Root cause: an unbounded λ-orbit tree, in a test command run without `ulimit`.
  - Change: a step limit and a leaf cap (an exception past 200,000 leaves), and every test command now runs under
    `ulimit -v`.
- **Driver results were lost on a kill, and killing the driver orphaned 8 workers.**
  - Change: workers append each leaf result at once to `out.w<pid>`, the driver resumes from all files, and workers
    set PR_SET_PDEATHSIG. Tested: 0 of 4 workers survive a SIGKILL of the driver.
- **The pool respawned failing workers in a loop.**
  - Root cause: each worker asked for a memory limit above the inherited hard limit.
  - Change: the limit is now min(requested, hard).
- **Futile GPU runs (RCWA K=3,R=2, and a queued K=4,R=2).**
  - Root cause: a slope bound makes a model impossible at those parameters.
  - Change: a pre-check that refuses such runs.
  - Lesson: derive the cheap necessary conditions before sizing a search.
- **Two control runs timed out without output.**
  - Root cause: one test included an infeasible 9^16 brute force, and output piped through `tail`/`grep` was lost on
    the kill.
  - Change: every brute-force space is sized before it runs, and controls write to files.
- **Survivor transfer from the GPU element by element** (minutes per run). Now done in bulk, with survivor lists
  capped and counted.
- **Two futile family targets (finite TI, 03:5x).**
  - Root cause: I did not check the laws' squaring lemmas against the family. TI squaring is a bijection, which E17260
    and E20911 exclude.
  - Change: a FUTILE table with reasons in `p9/tipa.py` (it exits with REFUSED). The running E20911 item and its
    queue were stopped (separate kills). The queue was rebuilt for E23337 and E23357.
  - The same reasoning shows the 2026-12-01 TI runs for those two laws were empty by necessity.
  - New standing rule (memory): necessary conditions first, refusals in code.
- **A general RCWA run that could not complete (04:06).** Its E9663 twin finished 0 of 205 top-level branches in
  2,400 s, so the E23357 twin was stopped at once rather than left for 40 minutes.
- **A queue launcher whose wait test could match itself** (`grep "refine 13 3"` over `ps` output includes the grep
  itself). It was caught before it mattered and fixed with the `[p]attern` form.
- **Two wrong coverage statements of mine about TI models of E23337/E23357.**
  - First, "up to 32" (from a summary). Then, at 04:11, a "gap" from 23 to 40, from reading only the 2026-12-01
    files.
  - The 2026-12-02 semiregular sweep had in fact closed N ≤ 40/41.
  - The duplicating runs were stopped after 4 minutes and restarted on new ground only (N = 41/42..48).
  - Rule reinforced: grep every result file of every tool for a family before calling coverage missing.
- **Futile time on m > 64 regular-automorphism cases.** They were OPEN at 300 s, with no information.
  - Root cause: encodings of 0.7-2.4 M clauses with unbroken symmetry.
  - Change: those workers were stopped and their cores moved to the affine search.
- **Earlier in the evening:** the corrections recorded in the NOTEBOOK.
  - A stale bound was taken from a report header. Rule since: grep the NOTEBOOK for the latest bound.
  - The M and P loop encodings were mixed (void UNSATs). The rule since: never mix them.
  - Monitors were deaf: uutils `cut` ignores stdbuf. Fix: `/usr/bin/grep --line-buffered` only.
  - The group-word runs were futile, by the submagma lemma.
  - The E23357 two-rule entry was corrected: a third reduction type exists.

## Disclosures

- **pyprover9 0.0.32** (PyPI, a Python package, allowed by the standing rule) was installed in the lab venv on
  2026-12-02 at 19:07. Its bundled Prover9 binary is used for the subvariety stage and the Prover9 checks.
- **The public write-up finite/PROOF.md** of singlelektron/sair-0034-countermodel (the E13102 finite proof) was read
  for orientation on 2026-12-02 (NOTEBOOK 19:34).
- **An accidental directory listing.** When I captured pyprover9's path, its printed banner was expanded by the shell
  as a glob. That caused an `ls` of the lab top level, one level deep.
  - It showed directory NAMES only, including `external/_quarantine_trace_tree` and `runs7h/alps_certs`.
  - No file inside them was listed, opened or read.
  - The path is now hard-coded (`runs9/subvar/p9run.py`).

- **A recursive grep from the lab root (about 10:1x).** While looking up the E13102 law text, I ran a recursive grep
  for the law string starting at the lab root. It may have traversed the rule-A4 trees (external/_quarantine_trace_tree,
  ALPS certs/llm_runs/baseline). Only matching law strings were printed; no witness, certificate or proof field was
  printed or used. Since then every search is restricted to NOTEBOOK.md, p9/ and runs9/.

## Compute and cost: please decide

- **VMs.** VM1 (<vm1-ip>) and VM2 (<vm2-ip>) ran nothing tonight, per your 18:12 instruction (Lean only).
  Together they cost about **$1.06/h. Please stop both** unless a Lean job is planned.
- **Local machine.** All jobs ran at nice 19.
  - CPU workers were capped by RLIMIT_AS; GPU jobs ran under `systemd-run --user --scope -p MemoryMax=...`.
  - Peak memory use was the 19 GB incident above. No OOM, no crash.
- **GPU (RTX PRO 6000):** used for the RCWA family (about 4e8 candidates/s) and, earlier, for group words and
  piecewise-linear fans. The SAT work is CPU-bound, so the GPU is idle for most of the E20911 line.

## Where things are

| Line | Code | Data and logs |
|---|---|---|
| Affine family | `p9/affstar.py`, `p9/affstarp.py` | `runs9/affstar/` (split_*.jsonl.w*, logs, run_split*.sh, converse_test.py) |
| Order 21 | `p9/loopsat2.py`, `runs9/loopsat2/order_cubes2.py` (resumable; `run_oc2_small.sh`, `run_oc2_big.sh`) | `runs9/loopsat2/n21.jsonl`, `n21.log`, `cubes_n21.jsonl`, `claims/` |
| Regular automorphisms | `p9/regstar.py` | `runs9/regstar/` |
| Subvarieties | `runs9/subvar/` | sweep_o*.jsonl, p9_o*.jsonl |
| RCWA | `p9/gpu_rcwa.py`, `p9/gpu_rcwa_bfs.py` | `runs9/rcwa/` (targets.jsonl, bfs_targets.jsonl, logs) |
| Semiregular sweep | `runs9/semireg/sweep_adaptive.py` | `runs9/semireg/` (still running, 1 worker) |

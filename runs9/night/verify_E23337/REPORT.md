# verify_E23337 -- skeptic report on the claims of agent E23337 (law x = ((y*x)*x)*(z*(x*z)))

Verdict: every machine-proved and hand-derived claim survives. The agent's "settled" flag is false (finite side open),
and that is the correct status: nothing here settles the finite side.

## Machine-proved claims (re-checked)
- lem_fix.p, lem_all.p, lem_more.p, lem_L6.p: the ONLY axiom in each file is the law itself; each conjecture was compared
  term by term with the claim and with formula f2 printed inside the Vampire proof (runs9/vmrun/E23337_lem_*.vampire.out,
  all "SZS status Theorem", proofs complete). Independent cross-check of Theorem F with a second prover (Twee, Skolemised
  goals, law only): v_F1.p, v_F2.p, v_F3.p -> runs9/vmrun/verify_E23337_F{1,2,3}.twee.out, all Unsatisfiable.
  (E 3.0 crashes on the VM with "sat_solver_init: Assertion" -- tool error, no information.)
- x_lc.p, x_d1.p: Twee Unsatisfiable; the extra axioms are hypotheses and are declared as such. Statements match.
- Finite model building: re-ran fmb_A.p and fmb_idem.p (verify_E23337_fmb_A / _fmb_idem .vfmb.out): both print
  TRYING [1..10] and then time out, so sizes 1..9 are refuted. Clauses of fmb_A.p (L15, L14, L3, L18, L17) and of
  fmb_idem.p (L12) are law-only consequences proved in lem_all/lem_more. fmb_B3.p additionally uses finT and tn1, both
  proved in v_caseB.p below.
- Columns/rows: re-ran fmb_col4b.p (reached TRYING [25] in 600 s) and fmb_row4b.p (reached TRYING [35]); sizes 1..16
  are what the hand bound n <= k^2 needs. Shape encoding m(Y,X) = g(Y,b(X)) / g(b(Y),X) with b four-valued is sound.
  Hand bound re-derived: x = R_{v(x)}(R_x^2(y0)) resp. x = L_{u(x)}(z0*(L_x(z0))).

## Hand-derived claims (re-derived, and machine-checked where first-order)
- v_caseB.p: law + ONE Dedekind axiom ("L_E injective on E*M => L_E maps E*M onto E*M", sound in every finite magma)
  proves for every idempotent E: only fixed point of L_e on T is e; e in M*x => x in T; finT; F_c misses M*c and V_c
  for c != e; lambda maps T\{e} to T\{e} with no 1- or 2-cycles; kappa(x) = e => x = e; eU; e6.
  Vampire: SZS status Theorem (runs9/vmrun/verify_E23337_caseB.vampire.out). This covers the case-B structure claim
  and every guarded clause of reduced_AB.p; the unguarded clauses are Theorem F + L3, L14, L17.
- "A_z independent of z => trivial": the agent's proof is correct, and the statement is true WITHOUT finiteness:
  x = B(w) = z*(w*z) for all z, take z = x: x*(w*x) = x, so x is the idempotent e (Theorem F(2)); hence B is constantly
  e, the law becomes ((y*x)*x)*e = x, R_e is onto, L6. Twee: v_Bconst.p -> verify_E23337_Bconst.twee.out Unsatisfiable.
- Nowhere right-cancellative; R1; R2: every step checked by hand (R2 uses F^3(e,z) = (e,kappa(z)) by L12 and
  kappa(x) = e => x = e).
- Hand proofs of L3, L14, L12, L15, L20, E3, E5, E7, E8, L17 and of Theorem F in REPORT.md of E23337 re-read step by
  step: no unjustified injectivity, no circularity.

## Remarks
- Claim "machine-proved" for the size bounds is exhaustive search, not an Unsatisfiable verdict (the agent says so).
- Nothing of mine is left running on the VM.

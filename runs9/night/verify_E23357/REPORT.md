# verify_E23357 -- skeptic's check of agent E23357's claims on  x = ((y*x)*y)*(x*(y*z))

Outcome: the agent claims NO settlement (both sides open); nothing to confirm as settled.  Every partial claim was
re-derived or re-run; no unsound axiom and no wrong step found.  Three small caveats at the end.

## Machine-proved claims (TPTP read line by line; law line = E23357 in every file; outputs end "RESULT: Unsatisfiable")
- Lemma I  t1_idem.p / E23357_t1_idem.twee.out: law + c*c=c, goal a=b.  OK (also a special case of Lemma L).
- Lemma L  g1_Lfix.p / E23357_g1_Lfix.twee.out: law + d*c=c, goal a=b.  OK.  INDEPENDENT RE-RUN with Vampire:
  runs9/vmrun/verify_E23357_g1v.vampire.out  "SZS status Unsatisfiable".
- (R') machine check added by me: g2_Rfix.p (law + c*d=c) with Twee: runs9/vmrun/verify_E23357_g2.twee.out Unsatisfiable.
- Lemma S  s1_lemmaS.p: OK; hand proof (REPORT sec. 2) checked step by step, correct.
- t2_Ainj.p: Twee's proof uses only inv2 (onto) + law.  t3_rcanc.p: rd1, rd2 + law.  Both OK.
- x4_T1.p: law + (T1), OK.  Step "tight => (T1)" re-derived: tight gives fibres of L_y of size n/r_y, fibre inside A_y(x)*M,
  A_y(x) |> x gives r_a = n/k_x, hence k_x <= r_y for ALL x,y; with sum r <= sum k all ranks are equal, n = k^2, fibre = row image.
- R1_reduced_fmb.p: each axiom (lemL, lemR, lemT, per2, f4, e2) re-derived as true in every nontrivial model; output shows
  TRYING [10] reached, so sizes 1..9 have no model.  My re-run (300 s limit) also reaches TRYING [10]:
  runs9/vmrun/verify_E23357_R1t.vfmb.out.  ("under 3 minutes" itself not timed; under 5 minutes is confirmed.)
- h2_chain2.p OK (and period 2 follows from (T) by hand anyway).

## Hand-derived claims (every step redone)
- (R'), (T), F4, chain relation x_{n+1}*x_{n-1}=x_n, periods 1,2,3, |T_x|>=2, theta_x: all correct.
- RECT: equations (I),(II) recomputed from the law; substitution correct; |Q|=1 then |P|=1.
- Affine: coefficients recomputed (B^3=0, A^2B+BA=1, A^3+AB+B^2A=0); each of the 12 steps of the ring computation checked.
- Projection models: side-chasing argument correct (R-index forces successor L returning to it; L-index needs L,L,R).
- Minimal model simple, no proper subalgebras: correct.  Szendrei 1990 statement (quasiprimal / affine / matrix power of a
  unary permutational algebra) matches my memory of the abstract and a web search of the citation.
- Counting facts: all three bounds and the "cubic" exclusion correct.
- Method result (a) shift theories: ultrapower + (M*)^Z argument correct; f5, f6, f7 are indeed of this kind.
  (b) idempotent power: correct after a small repair (see caveat 2).

## Caveats
1. The sentence "ONLY Dedekind-type axioms or global counting can settle the finite side" is an opinion, not a theorem:
   the conservativity proof covers single maps only (the agent says so itself).
2. In method result (b) the chosen bi-infinite orbit may run into a cycle; then F is not injective on C.  Repair: if any
   cycle exists send cycle-free components to it by height mod period, otherwise use the (then injective) bi-infinite orbit.
3. The FMB statement is Vampire's word (no certificate), as the agent says.

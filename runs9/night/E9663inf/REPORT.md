# E9663inf — infinite side of E9663  x = y*((z*y)*(x*(x*y)))  (dual E36487)

Agent E9663inf, night of 2026-12-01. Notation: L_y(w)=y*w, R_y(z)=z*y, f_y(x)=x*(x*y)=L_x^2(y), My = {z*y}.
The law reads  L_y ∘ L_c ∘ f_y = id  for every c in My.

## Hand-derived facts valid in EVERY model (finite or not)
- (F1) every L_y is onto; every f_y is one-to-one; L_c is one-to-one on Im f_y for c in My.
- (E3) [law with z:=x]  a*b = c  =>  b*(c*(a*c)) = a.
- (E2) with d=(z*y)*(x*(x*y)):  y*d = x  and  d*(x*(y*x)) = y   (law at (X,Y,Z)=(y,d,y)).  So y ∈ M·(x*(y*x)) for all x,y.
- (N1) a model in which every L_y is one-to-one is trivial  (then L_c f_y = L_y^{-1} forces L_{z*y} independent of z,
  hence z*y independent of z, hence 4-fold constant map = x).
- (N2) the stronger law E' : y*(w*(x*(x*y))) = x (z*y replaced by a variable) is trivial: overlap gives (x*y)*x = x,
  then a*(w*a) = a*b for all b.  So a model in which every R_y is onto is trivial.
- (N3) idempotent models are trivial: with x∘y := x*(x*y) the law at z:=y gives y∘(x∘y)=x, a semisymmetric quasigroup,
  so L_y^2 is a bijection.  More generally: if every y lies in My (e.g. a left identity exists) the model is trivial.
- (N4) no "linear" model x*y = A x + B y on any abelian group/monoid (A,B endomorphisms): B^2(1+B)A = 1 and BA^2 = 0
  give A = B(1+B)·BA^2 = 0.  Same for x*y = A(x)B(y) on any group, and for x*y = x·α(x^{-1}y) with α an endomorphism.

## Log
- 20:25 Bare law => x=y?  `triv.p`: Twee 2.6.1 1200 s: no proof (timeout, 1.7 M queued critical pairs, every rule so far
  is a "subterm rule" l -> proper subterm of l); Vampire casc 1200 s: Timeout.  (runs9/vmrun/E9663inf_triv.*.out)
- (N5, hand) right-cancellative models are trivial: by (E2) R_t with t=x*(y*x) sends every (c*f_y(x)), c in My, to y;
  right cancellation makes c*f_y(x) independent of c, and again right cancellation makes My a single element.
- Translation-invariant ansatz: on a group G put x*y = x·phi(x^{-1}y).  The law is equivalent to
  phi(c·phi(c^{-1}·g(u))) = u for all u in G, c in C = {v·phi(v^{-1})}, g(u) = u·phi(phi(u^{-1})).
  Necessary: phi onto, not one-to-one, no fixed point (else every y in My, N3), C != G (N2).
  For G = Z and phi affine on residue classes (Collatz-like) a slope count forces the slope set to contain 1 and an orbit
  {b, 1/(1-b), 1-1/b}, simplest {1, 2, -1, 1/2}.  `zsearch.py` (lazy backtracking, exhaustive for moduli 2,3,4,6, offsets
  |b|<=6, slopes 1,2,-1,1/2): NO solution; modulus 8 not exhausted (100 M nodes).
- 20:35 (N6, MACHINE) `s3_q.p`: law + S3 [(z*y)*(x*(x*y)) = q(x,y) independent of z] |- a=b, Twee: Unsatisfiable
  (runs9/vmrun/E9663inf_s3.twee.out).  So in every nontrivial model the code (z*y)*(x*(x*y)) of x under y really depends
  on z; "L_y^{-1}(x)-like" strengthenings are dead.  (Not a soundness issue: S3 is an extra hypothesis, the result is a
  theorem about all models: any model satisfying S3 is trivial.)
- 20:30 (N7, MACHINE + hand-checked) `t10_idemelt.p`: law + (e*e = e for ONE element e) |- a=b (Twee, Unsatisfiable,
  runs9/vmrun/E9663inf_t10.twee.out).  Hand version: e*((z*e)*e)=e; then u=(X*e)*e has e*u=e so u*e=e (law at (e,u,e));
  then law at (u,e): u=e; then v=X*e has v*e=e so law at (v,e): v=e, i.e. X*e=e for all X; then a = e*(e*(a*e)) = e.
  So a nontrivial model has NO idempotent element.
- `t4_transinv.p` (group G, x*y = x·phi(x^{-1}y)): Twee 240 s, no collapse (timeout): not excluded.
- 20:33 (N8, MACHINE) `n8_leftfix.p`: law + (u*e = e for ONE pair) |- a=b (Twee Unsatisfiable,
  runs9/vmrun/E9663inf_n8.twee.out; the proof first derives u = e, then uses N7).  So in a nontrivial model NO left
  translation has a fixed point: z*y != y for all z,y (equivalently y is never in My).
  E on the bare law: gave up.  (n9 "e*u = e" is NOT an extra hypothesis: the law at x=y gives y*d = y; it is the bare problem again.)
- 20:40 VM PROBLEM (not mine): the VM root disk is 100 % full (29G of 29G; ~/e13102/sair, 6.4 GB, appeared at 05:25 VM
  time).  vmrun writes EMPTY problem files (my n10, n11, n12 were written as 0 bytes), so no prover job submitted after
  about 20:36 is meaningful.  I did not delete anything.  From here on: hand proofs and the lab's own completion engine
  (p9.satmod.KB, local, light, EVIDENCE ONLY) via `kb_local.py` / `kb_trace.py`.
- (N9, hand from N8) a semisymmetric instance kills: if b*(a*b) = a for ONE pair then by (E2) at (x,y)=(b,a) every
  d in Code_a(b) has d*(b*(a*b)) = a, i.e. d*a = a, a left fixed point, so the model is trivial (N8).
  Hence in a nontrivial model  y*(x*y) != x  for all x,y.   [local KB agrees: `kb_trace.py "b*(a*b) = a"` collapses along this path]
- (N10, hand from N9) a code never equals x*y: if (z*y)*(x*(x*y)) = x*y then y*(x*y) = x, contradiction with N9.
- (N11, hand from N8) if x in Mc and c in M(x*c) then (x*c)*x = x  [law at (x, x*c, z) with z*(x*c)=c, and law at
  (x,c,t) with t*c = x]; so in a nontrivial model there are no t,z,c with z*((t*c)*c) = c.
- Every model has, for every c, some z with c*(c*z) = c  (u in Code_c(c), z in Code_c(u)); so "x*(x*y) = x" is NOT a
  forbidden coincidence (local KB: no collapse within its small budget either).
- 20:47 VM disk back to 65 %; jobs resubmitted under new tags.
- 20:50 (N9 certified) `n17_semisym1.p` Twee: Unsatisfiable (runs9/vmrun/E9663inf_n17b.twee.out).
- (N12, hand from N8) x*(x*x) != x in a nontrivial model: if x*(x*x) = x put y' = x*x; then x*y' = x and the law at
  (x,y',z:=x) reads y'*((x*y')*(x*(x*y'))) = y'*(x*(x*x)) = y'*x = x, a left fixed point.
- (N13, hand from N12) "left translations commute" (x*(y*z) = y*(x*z)) forces triviality: the law becomes
  L_x^2(c*(y*y)) = x for c in My, so f_w = id for w = c*(y*y), contradicting f_w(w) != w (N12).
- 20:52 `n10_sqfix.p` (a*(a*b) = b for one pair): Twee 150 s, no collapse (timeout) - not excluded.
- 20:53 `fix.p`: bare law, goal "exists S,T: S*T = T" (equivalent to triviality by N8, but a much nearer target):
  Vampire and Twee, 1200 s each, submitted.
- Local KB evidence (uncertified, `kb_local.py`, 8-40 s each): collapse for the extra identities left distributive,
  right distributive, (x*y)*y = x*y, (x*x)*y = x*y, x*(y*y) = x*y, (x*y)*x = y*x; no decision (unorientable) for
  medial, x*(x*y) = y*(y*x), x*(y*x) = x*x; no collapse in budget for single coincidences a*(a*b) = a,
  (e*b)*(a*(a*b)) in {b, e, e*b}.
- Structure of the completion of the bare law (local KB, 71 rules up to left sides of 65 symbols, `sp_check.py`):
  every rule is  y*(c*b) -> x  with b = normal form of x*(x*y) (0 mismatches): only "type-1" rules, i.e. inner-reduced
  instances of the law itself; the right side x is always a subterm of the left side, usually of the code c*b, but in 4
  rules x is a subterm of the DECODER y and not of c*b (example: y = m*(p*(p*D)), p = m*(n*m), D = (o*n)*(m*(m*n)),
  code p*n, value D).  So a size induction on |y|+|w| does not work directly.
- Selector designs on finite trees ("generic x*(x*y) = x", `designA.py`): first attempts fail on 25 % of small triples;
  by N10 the alternative "code = x*y" is impossible, so a nontrivial model is either free-like at generic triples
  or of the "x*(x*y) = x generically" kind (Hilbert-hotel chains needed for f_y to stay one-to-one); not resolved.
- 21:08 `fix.p` (bare law, goal: some left translation has a fixed point): Vampire casc 1200 s Timeout, Twee 1200 s
  timeout (runs9/vmrun/E9663inf_fix.*.out).  No sign of triviality.
- 21:10 `sandwich.p` (do the 16 order-5 laws with KNOWN infinite models - the ten KNOWN_AUSTIN_10 laws and E20911,
  E25087, E23337, E23354, E17260, E28740 - imply E9663 or E36487?  disjoint signatures, one Vampire job) submitted.
- 21:12 definitional extensions (conservative; a saturation would be a certificate of a nontrivial model):
  `def_dk.p` (k(x,y) = x*(x*y), d(z,y,x) = (z*y)*(x*(x*y))), `def_d.p`, `def_k.p`, `def_dkt.p` (+ t(x,y) = x*(y*x)).
  Hand analysis: with d and k every "formal" code is a d-term and the decode rule is y*d(z,y,x) -> x; the rules
  k(z,w)*k(x,z*w) -> d(z,z*w,x), x'*k(x,d(z',z,x')) -> d(z,d(z',z,x'),x), d(z1,y1,x1)*k(x,k(x1,y1)) -> d(z1*y1,k(x1,y1),x)
  absorb three families of derived rules, but the E2 family d(u,x,w)*(w*(x*w)) -> x has no d-name (u is free), which
  is why t(w,x) = w*(x*w) is added in `def_dkt.p`.
- 21:20 `sandwich.p`: Vampire 400 s, Timeout: none of the 16 known-model laws was shown to imply E9663 or E36487.
- 21:28 `def_dk.p`, `def_dkt.p`: Twee 240 s each, no saturation (rules keep growing; first 54 rules in
  runs9/vmrun/E9663inf_defdk.twee.out).
- 21:29 (N14, MACHINE) `s_medial.p`: law + medial identity |- a=b (Twee Unsatisfiable, runs9/vmrun/E9663inf_med.twee.out).

## SUMMARY (written 21:35)
STATUS OF THE TARGET: NOT SETTLED.  No nontrivial model was constructed and x = y was not derived.

What is established (every statement is about ALL models of E9663; "trivial" = one element):
 machine-proved (Twee 2.6.1 on the VM; file -> output):
  N6  S3 [(z*y)*(x*(x*y)) independent of z] => trivial        s3_q.p        -> runs9/vmrun/E9663inf_s3.twee.out
  N7  one idempotent element => trivial                        t10_idemelt.p -> runs9/vmrun/E9663inf_t10.twee.out
  N8  one left fixed point u*e = e => trivial                  n8_leftfix.p  -> runs9/vmrun/E9663inf_n8.twee.out
  N9  one semisymmetric instance b*(a*b) = a => trivial        n17_semisym1.p-> runs9/vmrun/E9663inf_n17b.twee.out
  N14 medial => trivial                                        s_medial.p    -> runs9/vmrun/E9663inf_med.twee.out
 hand-derived (arguments above): N1 left-cancellative, N2 all R_y onto, N3 every y in My (left identity, idempotent
  magma), N4 linear/affine on abelian groups and monoids, phi(a)psi(b) on groups, N5 right-cancellative, commutative,
  right identity, N10 a code equal to x*y, N11 (x in Mc and c in M(x*c)), N12 x*(x*x) = x, N13 commuting left
  translations: each forces triviality.
 So a nontrivial model is rigid/"free-like": no idempotent, no left translation with a fixed point, y*(x*y) != x,
 x*(x*x) != x, x*y != y, x*(x*y) != x*y, codes (z*y)*(x*(x*y)) differ from x, from x*y, from x*(x*y) and genuinely
 depend on z, not cancellative on either side, not commutative, not medial, no one-sided identity.
 Not excluded (no collapse found): single coincidences a*(a*b) = a (these exist in every model: c*(c*z) = c for
 z in Code_c(Code_c(c))), a*(a*b) = b, a*a = b*b; the homogeneous ansatz x*y = x·phi(x^{-1}y) on a non-abelian group.
 Negative searches: bare law => x = y (Twee, Vampire 1200 s; E gave up); bare law => some left fixed point (Twee,
 Vampire 1200 s); Collatz-like homogeneous models on Z (exhaustive for moduli 2,3,4,6); sandwich with 16 known laws;
 completion with definitional symbols d, k, t.

## Proposed route to a proof that the law is an Austin law (conjectures, with the evidence found)
 The free model should be the set N of normal forms of the infinite system R = { y*(c*b) -> x : c in N∘y, b = x∘(x∘y) }
 (inner-reduced instances of the law, "type-1 rules").  Evidence: all 71 rules of the local completion have exactly this
 shape with b = nf(x*(x*y)); Twee's completion ran through 1.7 million critical pairs without a collapse.
 What a proof needs (one simultaneous induction): (J) f_y one-to-one on N; (NF) no y decodes a pair whose first
 component is a left multiple of y unless the second is in Im f_y ...; the obstacle is that "c in N∘y" has witnesses z
 that are NOT subterms of the redex (E2: c ◁ a·(c·a) with witness z = k·(a·(a·c)), k any left multiple of c), and
 that the value x can sit inside the decoder y rather than inside the code (4 of 71 rules), so no naive size induction
 works.  A formalization should carry the relation ◁ ("is a left multiple of") as part of the inductive data.
- 21:35 (N15, MACHINE) `s_ffsym.p`: law + x*(x*y) = y*(y*x) |- a=b (runs9/vmrun/E9663inf_ffsym.twee.out).
- 21:37 (N16, MACHINE) `s_xyx_xx.p`: law + x*(y*x) = x*x |- a=b (runs9/vmrun/E9663inf_xyxxx.twee.out).
- 21:42 `n16_ffix.p` (one pair with a*(a*b) = a): Twee 200 s, no collapse (expected: such pairs exist in every model).
  `n19_type2.p` (a "type-2 decode": x*(x*y) = (t*c)*(w*(w*c)) with c = z*y): Twee 240 s, no collapse - so it is NOT
  shown that such configurations are impossible in an arbitrary nontrivial model (they do not occur among the 71
  completion rules of the free model).
- END 21:45.  Files: all *.p in this folder carry a comment line stating the extra hypothesis; prover outputs are in
  runs9/vmrun/E9663inf_*.out.  Scripts: kb_look.py, kb_local.py, kb_trace.py, sp_check.py (local KB, evidence only),
  zsearch.py, zsearch_sign.py (Z ansatz), designA.py (failed selector design).

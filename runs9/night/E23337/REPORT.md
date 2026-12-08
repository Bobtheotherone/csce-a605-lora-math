# E23337  x = ((y*x)*x)*(z*(x*z))   (dual E23354) -- finite side.  Agent E23337, night of 2026-12-01

## SUMMARY (written last, 21:55)
STATUS: finite side of E23337 NOT settled.  What is new:
1. THEOREM F (machine-proved, Vampire, law only -- holds in every model, finite or not):
   a model has at most one idempotent e;   y*x = y  <=>  x = y = e;   y*x = x  =>  x = e.
   So a nontrivial model is of exactly one of two kinds:
   (A) no idempotent: the table has NO entry y*x in {x, y};
   (B) one idempotent e: V_e = {e} (z*(e*z) = e for all z), e*x = e iff x = e, (y*x)*x = e only if x = e,
       y*x = e forces x = (e*x)*((e*x)*e), R_e^3 = const e; FINITE: L_e is a permutation of T = e*M whose only
       fixed point is e, and x -> e*(x*e) has a cycle of length >= 3 inside T\{e} (so |T| >= 4).
2. Equivalent conditions for the existence of an idempotent (machine-proved): some x in U_x; some x in V_x; a 2-cycle
   of ~>; a fixed point of a right translation; a fixed point of a left translation; (z*w)*z = w for some z,w;
   V_x meets M*x for some x; x*x in U_x for some x.   (Also: R_x^2 constant for some x  =>  x is the idempotent.)
3. A nontrivial finite model is nowhere right-cancellative (no R_x injective, no A_z injective, no constant column), so
   it is not a quasigroup and the E13102 loop black box cannot be reached via bijective translations; and A_z(x) is
   NOT independent of z in a nontrivial finite model (if it were, the model would be trivial).
4. Reduced theory for model search: reduced_AB.p (sound for every nontrivial finite model, implies the law; the
   definitional encoding has <= 5 variables per clause).  Case files fmb_A3.p, fmb_B4.p.  vfmb: no model of size <= 9
   in either case (10x faster than the plain law); size 10 not decided in 1200 s.
5. No proof was found for either case: Twee/Vampire with the T-permutation axiom (case B) and with periodic-point
   axioms (fin_AB.p) time out; small cycle configurations (2-cycle of |>, 2-cycle of R_x, Fibonacci period 4) are not
   shown to force an idempotent.
Files: all TPTP inputs are in this folder; outputs in runs9/vmrun/E23337_*.out.

Notation.  R_x(y)=y*x, L_x(y)=x*y, S_x(y)=(y*x)*x=R_x^2(y), A_z(x)=z*(x*z)=L_z R_z(x).
U_x := R_x^2(M) = {(y*x)*x},  V_x := {z*(x*z) : z}.   Write  u |> x  for u in U_x,  x ~> v  for v in V_x.

## 0. Reformulation (hand, trivial)
LAW  <=>  for every x:  U_x * V_x = {x}   ("the rectangle U_x x V_x of the table is constant x").
Equivalently  R_v o R_x^2 = const_x for every v in V_x;  L_u o A_z fixes x for every u in U_x.
The n rectangles U_x x V_x are pairwise disjoint in M x M.

## 1. Hand-derived lemmas (no finiteness needed unless said)
(L1) x ~> v  =>  x*v |> v.          [pick u |> x: u*v=x, so x*v=(u*v)*v.]
(L2) u |> x ~> v  =>  u ~> v*x.     [v*(u*v)=v*x is A_v(u).]
(L3) x ~> x  (x = z*(x*z) for some z)  =>  x*x = x.
     [L1: x*x |> x; law: (x*x)*x = x, so x = S_x(x) |> x; law: x*x = x.]
(L4) x0 ~> x1 ~> x2  =>  (x0*x1)*x2 = x1.   [L1 + law.]
(L5) 2-cycle x0 ~> x1 ~> x0  =>  p = x0*x1 is idempotent.  [L4: (x0x1)x0 = x1, so A_{x0}(p)=x0*(p*x0)=p; L3.]
(L6) If some R_x is onto, M is trivial.
     [U_x = M, so m*v = x for all m, any v in V_x; then U_v = {x}, so x*V_v = v; law with z:=v:
      ((y t) t)*(v*(t*v)) = ((y t) t)*(v*x) = t for all t,y; t:=x gives M*(v*x) = x (R_x^2 onto), t:=v gives
      x*(v*x) = v; hence v = x, so M*x = {x} and R_x onto forces |M| = 1.]
(L7) FINITE: no R_x is injective and no A_z = L_z R_z is injective unless |M| = 1 (injective => bijective => L6);
     no u lies in all U_x and no v lies in all V_x.  No column is constant (R_x = const c => s = x*c lies in every
     V_t => R_s onto => L6).  So a nontrivial finite model is nowhere right-cancellative: it is far from a
     quasigroup, and the E13102 black box (which lives in loops) cannot be reached through bijective translations.
     MACHINE: law + "all left translations bijective" |- trivial (Twee, no finiteness): x_lc.p,
     runs9/vmrun/E23337_x_lc.twee.out = Unsatisfiable.
(L9) Minimal counterexample: simple, every proper submagma is a singleton {idempotent}; the relation
     "same row and same column" is a congruence, so it is equality (faithful).
(L10) x is determined by (column of x, column of A_z(x)):  n <= (number of distinct columns)^2.

## 2. Idempotents (hand-derived, NO finiteness)
(L11) d |> x ~> d  =>  x = d*d.
(L14) x |> x  (x = (y*x)*x for some y)  =>  x*x = x.
     [law: x*v = x for v in V_x (a). So x = (x*v)*v |> v, hence x*w = v for all w in V_v (c). A_v(x) = v*(x*v) = v*x
      is in V_x, so by (a) x*(v*x) = x, i.e. A_x(v) = x is in V_v; (c) with w = x: x*x = v. So V_x = {x*x}.
      A_x(x) = x*(x*x) is in V_x and equals x by (a); so x = x*x.]
(L12) e idempotent  =>  V_e = {e}:  z*(e*z) = e for ALL z.   [the argument above with x = e gives V_e = {e*e}.]
(L15) c*x = c for some c, x (a fixed point of a right translation)  =>  p = (x*c)*c is idempotent.
     [g = x*c = A_x(c) in V_c; p = g*c = S_c(x) in U_c; law: p*g = c; so A_g(p) = g*(p*g) = g*c = p; L3.]
(L17) (z*w)*z = w  =>  z*w idempotent.     (L18) z in V_x and z in M*x  =>  z*x idempotent.
SUMMARY: the following are equivalent in any model: an idempotent exists; some x |> x; some x ~> x; some 2-cycle of ~>;
     some right translation has a fixed point; some V_x meets R_x(M); some R_z L_z has a fixed point.
(E3) e idempotent.  T := e*M.  For c in T (c = e*z): e = z*c is in M*c, so e*c = (z*c)*c |> c; and
     A_{e*c}(c) = (e*c)*(c*(e*c)) = (e*c)*e is in V_c (using L12).  Law:  c = (e*c)*((e*c)*e).
     Hence L_e maps T into T injectively, with left inverse d -> d*(d*e).
     Generally kappa(x) := (e*x)*e is in V_x for every x, and R_e^3 = const e.
     FINITE: L_e permutes T, and its cycles are cycles of |> (e*c |> c); its only fixed point is e
     (e*c = c => c |> c => c*c = c, and c*(e*c) = e gives c = e).  If T = {e} then R_e is constant => trivial.
     So:  FINITE + idempotent + "every cycle of |> is a single point"  =>  trivial.
     And finite models always contain cycles of |> (e.g. of x -> (x*x)*x).  So the whole finite problem follows from
     (Q)  CONJECTURE: in a finite model, u_{k+1} |> u_k (k mod m) forces u_0 = ... = u_{m-1}.
     Twee does not prove (Q) for m = 2 from the law alone in 300 s (x_tri2.p, timeout) -- finiteness must be used again.

## 3. Restricted systems (machine, exploratory)
- |U_x| = |V_x| = 1 (R_x^2 constant and z*(x*z) independent of z): collapses equationally. Hand proof by "class
  bookkeeping" (B(x*z) = psi(z), psi(x*z) = B(x)) and Twee: x_d1.p, runs9/vmrun/E23337_x_d1.twee.out = Unsatisfiable.
- law + idempotent alone: Twee 300 s no collapse (x_idem.p, timeout) -- as expected, finiteness is needed.

## 4. More "coincidence => idempotent" lemmas and the smallest-counterexample theorem (hand-derived, 20:45)
(L20) y*c = c (fixed point of a LEFT translation) => c idempotent.
     [s = c*c = (y*c)*c is in U_c, so s*v = c for v in V_c; c*s = A_c(c) is in V_c, so s*(c*s) = c, i.e. A_s(c) = c,
      c in V_c, L3.]   More generally (L22): u in U_c and c*u in V_c => c idempotent; (L21) c*c in U_c => c idempotent.
(E5) e idempotent, e*x = e => x = e.   [L13: x = ((e*x)*x)*((e*x)*e) = (e*x)*(e*e) = e.]
(E7) e idempotent, e in U_x (e = (y*x)*x) => e*x is idempotent.
     [e*V_x = x; L2: e ~> v*x, so v*x = e for all v in V_x (V_e = {e}); e*x |> x (as e in M*x), so L2: e*x ~> v*x = e;
      x*(e*x) = e (L12) gives e*(e*x) |> e*x; law at e*x: (e*(e*x))*e = e*x, i.e. kappa(e*x) = e*x in V_{e*x}; L3.]
(E8) e, p idempotent => e*p idempotent.   [kappa_e(p) = (e*p)*e lies in V_p = {p}; so (e*p)*e = p; L17.]
     So the idempotents form a SUBMAGMA.
THEOREM M (hand-derived).  Let M be a nontrivial finite model of E23337 of smallest size.  Then
     (i) M has at most one idempotent;   (ii) y*x = y implies x = y = e (the idempotent), and y*x = x implies x = e.
     So either (A) the table has NO entry y*x in {x, y} at all, or (B) there is exactly one idempotent e and the only
     such entries are e*e = e and y*e = e.
  Proof. Every proper submagma is a model, hence trivial. The idempotents form a submagma I (E8). If I = M then
  V_x = {x} for all x (L12), i.e. z*(x*z) = x, so every R_z is injective, hence bijective, contradicting L6. So
  |I| <= 1. If y*x = y then (x*y)*y is idempotent (L15) so equals e; then e in U_y, so e*y is idempotent (E7), e*y = e,
  y = e (E5), and e*x = e gives x = e.  If y*x = x then x is idempotent (L20).  QED
Finite-model-search theories for the two cases: fmb_A.p / fmb_A2.p (case A), fmb_B.p / fmb_B2.p (case B); a smallest
finite model, if one exists, is a model of one of them (and vfmb enumerates sizes in increasing order, so nothing is lost).

## 5. Machine runs (VM, p9.vmrun; outputs in runs9/vmrun/E23337_*.out)
- idemfin.p (law + idempotent e + "L_e bijective on e*M"), Twee 600 s and Vampire 600 s: NO proof (timeout).
  Twee's completion confirms the hand lemmas as rewrite rules: m(X,m(e,X)) -> e (L12),
  m(m(m(X,Y),Y),m(m(e,Y),e)) -> Y (E3), m(m(m(X,e),e),e) -> e.
- Finite model building with the DEFINITIONAL encoding (s(y,x)=(y*x)*x, a(z,x)=z*(x*z), law m(s,a)=x; 5 variables
  per flattened clause instead of 7), 1200 s each:
    fmb_plain.p (law only)              : no model of size <= 8, stuck in size 9.
    fmb_idem.p  (law + idempotent)      : no model of size <= 9, size 10 not finished.
    fmb_A.p     (case A of Theorem M)   : no model of size <= 9 (reached size 10 after 104 s), size 10 not finished.
  => no nontrivial model of size <= 9 (re-confirms the known bound), and the Theorem-M encodings are ~10x faster.
- lem_all.p (L3, L14, L15, L17, L20, L12, E3, E5, E7, E8 as one conjecture, law only): Vampire THEOREM in 1.8 s
  (runs9/vmrun/E23337_lem_all.vampire.out).   lem_L6.p (R_a onto => trivial; R_a constant => trivial): Vampire THEOREM
  (runs9/vmrun/E23337_lem_L6.vampire.out).   So every first-order ingredient of Theorem M is machine-proved; the only
  non-machine step is the standard minimality argument (a proper submagma of a smallest model is a smaller model).
    fmb_B3.p    (case B of Theorem M, with the T-permutation and E6 clauses): no model of size <= 9, size 10 not
                finished in 1200 s.
  So vfmb cannot decide size 10 in 20 minutes even with all pruning; larger sizes need a dedicated SAT encoding
  (the theories fmb_A3.p and fmb_B4.p are the recommended inputs: sound for a smallest model, <= 5 variables/clause).

## 6. Theorem F (21:25): the fixed-point statements hold in EVERY model (no minimality, no finiteness)
The idempotents I form a submagma (E8); inside I every V_x = {x} (L12), so R_z is injective on I, while the law with
v = x gives ((y*x)*x)*x = x, i.e. R_x^3 is constant on I; an injective constant map forces |I| <= 1.  Hence
THEOREM F.  In every model of E23337 (finite or not):
   (1) there is at most one idempotent e;
   (2) y*x = y  <=>  x = y = e;        (3) y*x = x  =>  x = e.
(Proof of (2),(3) as in Theorem M, using (1) instead of minimality.)  So for ALL models: either (A) the table has no
entry y*x in {x,y}, or (B) there is exactly one idempotent e and such entries occur only in column e (y*e = e).
The search theories fmb_A*.p / fmb_B*.p are therefore sound for every finite model, not only for a smallest one.
Machine check: lem_fix.p.

## 7. Further hand-derived consequences (any model unless marked FINITE)
(U1) If R_x^2 is constant then x = e.  [Its value u satisfies (u*x)*x = u and ((u*x)*x)*x = u, so u*x = u; Theorem F.]
     So |U_x| >= 2 for x != e; FINITE: R_x permutes its stable image W_x (inside U_x) without fixed points (x != e).
(U2) FINITE, x != e:  V_x is disjoint from R_x(M) (L18 + E7), V_x*x and x*x lie in R_x(M) \ R_x^2(M); x is not in R_x(M).
     So every column x != e has "depth" at least 2:  M > R_x(M) > R_x^2(M)  strictly.
(V1) FINITE: z*(x*z) is NOT independent of z in a nontrivial model (contrast with E13102).
     [If A_z = B for all z, a B-periodic point x_k = B(x_{k-1}) gives x_k = x_k*(x_{k-1}*x_k), a fixed point of a right
      translation, so x_k = e (Theorem F); so B^N = const e; B(x) = kappa(x) = e forces x = e by the T-permutation.]
(B-structure) Model with idempotent e:  V_e = {e};  e*x = e iff x = e;  (y*x)*x = e only if x = e;
     y*x = e implies x = (e*x)*((e*x)*e);   x*(e*x) = e for all x;   R_e^3 = const e;
     FINITE: T = e*M is permuted by L_e without fixed points other than e, T = {x : e in M*x}, the fibres
     F_c = {x : e*x = c} (c in T) satisfy F_e = {e}, R_c(F_c) = {e}, L_c injective on F_c, F_c disjoint from
     M*c and from V_c (c != e); lambda(x) = e*(x*e) maps T\{e} into itself without 1- or 2-cycles, so T\{e} contains
     a cycle d_0 ~> d_1 ~> ... of length >= 3 with d_{i+1} = e*(d_i*e); |T| >= 4.
(A-structure) Model without idempotent: y*x is never x or y; no x in U_x or V_x; no 2-cycles of ~>;
     FINITE: every Fibonacci sequence f_{k+2} = f_k*f_{k+1} is eventually periodic with period not dividing 6 and >= 4.
(Tiled case) If the rectangles U_x x V_x cover M x M, then u*v = x iff u |> x ~> v, and U_x is contained in P_x
     (u |> x implies u ~> x); the model is then a pair of relations (|>, ~>) with unique-middle property.

## 8. Conditional reductions (precise statements)
(R1) FINITE model + idempotent + "every cycle of |> inside T is a point"  =>  trivial.           [section 2, E3]
(R2) FINITE model in which every periodic point of the Fibonacci map (a,b) -> (b,a*b) is a constant pair (e,e)
     =>  trivial.   [then an idempotent e exists; the sequence from (e,z) is e,z,e*z,e,kappa(z),e*kappa(z),...; so
     kappa^N(z) = e, and kappa(x) = e forces x = e in a finite model.]
(R3) FINITE nontrivial model  =>  model of theory A (fmb_A3.p) or of theory B (fmb_B4.p); both imply the law.
- lem_fix.p (Theorem F, law only): Vampire THEOREM (runs9/vmrun/E23337_lem_fix.vampire.out).
- h_rcyc2.p (law + no fixed points + a 2-cycle of a right translation): Vampire 300 s timeout (no forced idempotent
  found).   x_tri2.p (2-cycle of |>, goal u = x): Twee 300 s timeout.
- lem_more.p (2-cycle of ~> => idempotent, L18, L21, L22, "V_x*x meets U_x", U1, and the two case-B facts
  "T meets P_e only in e", "V_c misses F_c"): Vampire THEOREM (runs9/vmrun/E23337_lem_more.vampire.out).
- sanity_nolaw.p (reduced_AB.p without the law clause): vfmb Satisfiable -- the pruning clauses are consistent.
- h_fib4.p (law + no fixed points + Fibonacci cycle of period 4): Vampire 300 s timeout.
- fmb_col4.p (law + "at most 4 distinct columns", no pruning): vfmb 1200 s, no model of size <= 8 (stuck in size 9).
- q_cols.p ("equal columns => equal elements", law only): Vampire 240 s timeout (probably not a theorem).
- fin_AB.p (reduced theory + periodic-point axioms for R_x, A_z, L_x; "Unsatisfiable" would settle the finite side):
  see the last lines of this report for the outcome.
- fin_AB.p: Vampire (casc, 900 s) TIMEOUT; E 3.0 aborted with an internal assertion (tool error, no information).
  So the direct refutation attempt failed: the finite side stays open.
- q_sq.p ("squaring is injective", law only): Vampire 240 s timeout (not established).

## 9. Open points / next steps
(N1) Case A (no idempotent): no Dedekind-type self-map was found.  The mechanism that works in case B (E3: for c in
     Div(g) = {c : g in M*c}, c = (g*c)*((g*c)*A_c(g)) with A_c(g) in V_g) needs an element g with |V_g| = 1.
     Question: does a finite model without idempotent contain g with V_g a singleton?  Or: prove that a finite model
     has an idempotent (equivalently, by Theorem F: some right translation has a fixed point).
(N2) Case B: find a second finiteness argument.  Candidates: fibre sizes |F_c| along cycles of L_e on T (q_fibre.p asks
     whether L_c maps F_c into F_{e*c}); injectivity of d -> d*e or of lambda on T; the lambda-cycle of length >= 3 in
     T\{e}.
(N3) Model search: use reduced_AB.p (or the case files fmb_A3.p / fmb_B4.p) with a dedicated SAT solver for sizes
     10..16; vfmb needs > 20 min for size 10.  Every nontrivial finite model has >= sqrt(n) distinct columns (L10).
(N4) The what-if files h_*.p (does a small cycle of R_x, of |>, of ~>, or of the Fibonacci map force an idempotent?)
     deserve longer runs: a uniform positive answer for cycles of R_x would prove "finite => idempotent".
- q_fibre.p (law + idempotent: e*((e*x)*x) = e*(e*x) ?): Vampire 240 s timeout (not established).

## 10. Special shapes excluded completely (reduced theory + shape, vfmb)
(S1) fmb_col4b.p: "at most 4 distinct columns".  Such a model has <= 16 elements (L10: x is determined by the column
     class of x and the column class of one element of V_x).  vfmb refuted every size 1..29 (final log line: TRYING [30]; runs9/vmrun/E23337_fmb_col4b.vfmb.out).
     => NO nontrivial finite model of E23337 has fewer than 5 distinct columns.
(S2) fmb_row4b.p: "at most 4 distinct rows".  Such a model has <= 16 elements (x = u*v with v = A_{z0}(x) depending
     only on the row class of x, so x is determined by the row classes of x and of one u in U_x).
     vfmb refuted every size 1..39 (final log line: TRYING [40]; runs9/vmrun/E23337_fmb_row4b.vfmb.out).
     => NO nontrivial finite model has fewer than 5 distinct rows.
(These use reduced_AB.p, i.e. Theorem F and the T-permutation clause; the unpruned fmb_col4.p only reached size 9.)
- fmb_col5b.p (5 columns, heavy encoding with an extra table g): only reached size 9.
- fmb_col5c.p (5 columns, LIGHT encoding y*x = y*b(x), 600 s): no model of size <= 10 (stopped in size 11).
  The light encoding is the one to use for "at most k distinct columns/rows" (fmb_row5c.p, fmb_col6c.p are prepared,
  not run).
- fmb_rank4b.p ("every column takes at most 4 values", which forces |M| <= 16): no model of size <= 9, size 10 not
  finished in 800 s.
(End of session 22:28.  Nothing of mine is left running on the VM except jobs that end by their own time limits.)

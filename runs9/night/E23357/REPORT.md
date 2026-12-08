# E23357  x = ((y*x)*y)*(x*(y*z))   (dual E23653) -- night report, agent E23357

## 0. SUMMARY (written last)
STATUS: NOT SETTLED on either side.  No finite model, no infinite model, no proof of collapse.  What is new:
 A. Forbidden patterns, machine-proved with Twee (each: law + pattern => a = b), valid in EVERY nontrivial model:
    no idempotent (Lemma I); no fixed point of a left translation, x*y != y (Lemma L); hence by hand x*y != x (R'),
    (y*x)*y not in {x, y, y*x} (T); T_x = {(y*x)*y} has >= 2 elements for every x; no tau-chain of period 1, 2, 3.
 B. Impossible shapes of models (machine and/or hand): (y*x)*y independent of y (Lemma S); all right translations bijective;
    y -> (y*x)*y onto for all x; full row x column rectangle (RECT); linear/affine over any ring, any characteristic;
    matrix powers of unary algebras (coordinate projections); "tight"/net-like models where n = r_y k_v (section 12).
 C. A least nontrivial finite model is simple with no proper subalgebras, hence (Szendrei 1990) QUASIPRIMAL (section 7).
 D. Counting facts for finite models (section 3): y |> v => n <= r_y k_v; left divisors of q lie in M*q; sum r <= sum k.
 E. Method result (section 11): periodic-orbit and idempotent-power axioms are conservative (ultrapower argument); only
    Dedekind-type axioms or counting can settle the finite side, and for this law no variable but x is recoverable.
 F. Reduced theory for SAT: R1_reduced_fmb.p (finite models = nontrivial finite models of the law; sizes <= 9 refuted in
    3 minutes with the pruning lemmas; size 10 open).

Notation: A_y(x) = (y*x)*y;  L_a(b) = a*b;  I_y = y*M (image of L_y);  y |> v  means v in I_y;  T_x = {A_y(x) : y}.
All statements below hold in EVERY model of the law unless "finite" is said.

## 1. Elementary consequences (hand-derived, no finiteness)
(F0) every element is a product (x = A_y(x) * ...), so  U_y I_y = M.
(F1) the law is:  y |> v  ==>  A_y(x) * (x*v) = x.   Equivalently L_{A_y(x)} o L_x o L_y is the CONSTANT map x.
     => a nontrivial model is never a left quasigroup; left translations collapse.  (Dedekind axioms for L_a are useless here.)
(F2) A_y(x) |> x  for all x,y  (T_x is a set of left divisors of x).
(F3) [law with y := A_c(b), v := b]   A_{A_c(b)}(x) * (x*b) = x   for all x,b,c.
(F4) [law at (a, x, v) with a = A_y(x), using a*(x*v) = x]   A_x(a) * x = a   for every a in T_x,
     i.e.  ((x*a)*x)*x = a.   So T_x is contained in M*x, and R_x o R_x o L_x is the identity on T_x.
(F5) chain: for ANY x_{-1}, x_0 put x_{n+1} = (x_{n-1}*x_n)*x_{n-1}.  Then for n >= 1:  x_{n+1}*x_{n-1} = x_n,
     and for n >= 2:  p_n := x_{n-1}*x_n = A_{x_n}(x_{n-2}),  p_n*x_{n-1} = x_{n+1},  p_{n+1}*p_n = x_{n-1}.
     (tau(u,w) = (w, A_u(w)) on M x M; in a finite model tau has periodic orbits.)

## 2. Lemma S (hand-derived): if (y*x)*y does not depend on y, the model is trivial
(This is the E33273-style situation "A'_y independent of y"; here it kills the model outright.)
Assume (S1) (y*x)*y = B(x), hence (S2) B(x)*(x*v) = x for all x,v (every v is a product).
 1. y:=B(x), x:=x*v in S1:  B(x*v) = x*B(x) =: beta(x)   (independent of v).  So B = beta(x) on I_x.
 2. g := beta(x) lies in I_x, so B(g) = g.  For a fixed point g:  g*(g*v) = g (S2), s := g*g has B(s) = beta(g) = s,
    S1 (x=y=g): s*g = g, so s = s*(s*g) = s*g = g.  So fixed points are idempotent and I_g is contained in B^{-1}(g);
    conversely B(x) = g gives x = g*(x*v) in I_g.  So I_g = B^{-1}(g).
 3. c := B(x): S2 gives x in I_c, so step 1 gives B(x) = beta(c), i.e. c = c*B(c), so c in I_c and B(c) = beta(c) = c.
    Hence B^2 = B, F := im B = Fix B, M is the disjoint union of the I_c (c in F), and x = B(x)*beta(x) (S2 with v = B(x)).
 4. B(y*x) = beta(y); (y*x)*y lies in I_{y*x}, so B((y*x)*y) = beta(y*x); but (y*x)*y = B(x) is fixed: beta(y*x) = B(x).
    So y*x = beta(y)*B(x) and (y*x)*y = B(x)*B(y).  S1: B(x)*B(y) = B(x): F is a left-zero band, x = B(x)*beta(x) = B(x),
    B = id, and S1 reads (y*x)*y = y*... = x with u*v = u, i.e. y = x.  Trivial.   []

## 3. Rows and columns (hand-derived, no finiteness unless said)
(J1) if y |> v then x -> (y*x, x*v) is injective (x = ((y*x)*y)*(x*v)).  Hence x is determined by its row class
     (L_x) and its column class (u -> u*x): M embeds in P x Q, P = M/same-row, Q = M/same-column, and x*v = F(row(x), col(v)).
(RECT) Lemma: if M = P x Q is the FULL rectangle (row class and column class independent) the model is trivial.
     Proof (2-sorted rewriting, f: PxQ->P, g: PxQ->Q, x*v = (f(x1,v2), g(x1,v2))): the law is
       (I)  f(f(f(a,s),t), g(b,g(a,r))) = b,   (II) g(f(f(a,s),t), g(b,g(a,r))) = s    for all a,b in P; s,t,r in Q.
     Put a := f(a',s'), s := t', t := g(b',g(a',r')) in (II): the inner f(f(f(a',s'),t'),g(b',g(a',r'))) is b' by (I), so
       g(b', g(b, g(f(a',s'), r))) = t'  for all t': Q is one point; then (I) gives f(f(f(a))) = b: P is one point.  []
(F6) D(q) := {x : x |> q} is contained in M*q (x |> q, q = x*t  ==>  x = a*q with a in T_x).
Finite counting (r_y = |y*M| row rank, k_v = |M*v| column rank, n = |M|):
   y |> v  ==>  n <= r_y * k_v ;   |D(q)| <= k_q, so  sum_y r_y <= sum_q k_q ;   r_y <= k_x * min_{v in x*M} k_v  for all x,y.
   These force column ranks >= about sqrt(n) on average; the tight case is n = k^2, r = k (shape of Lemma S: M inside F x F)
   with D(q) = M*q for every q.  (The "cubic" case n = k^3, r = k^2 is impossible: it violates sum r <= sum k.)

## 4. Machine results (VM, Twee 2.6.1).  EXPLORATORY hypotheses (not finite consequences) unless marked FINITE-SOUND
- t2_Ainj.p   law + "u -> (u*w)*u is onto for every w" (only the onto half is used in the proof)  => a = b.  Unsatisfiable.
              (by hand: T_w = M and T_w inside D(w) make every row onto, so in a finite model every L is a bijection and L L L = const.)
- t3_rcanc.p  law + all right translations bijective (rd)  => a = b.  Unsatisfiable (runs9/vmrun/E23357_t3_rcanc.twee.out).
              COROLLARY (finite): a nontrivial finite model has a non-injective right translation.
- s1_lemmaS.p law + ((y*x)*y = bb(x))  => a = b.  Unsatisfiable: Lemma S machine-checked (runs9/vmrun/E23357_s1_lemmaS.twee.out).
- t1_idem.p   law + an idempotent c*c = c  => a = b.  Unsatisfiable (76 rules; c becomes a left zero: c*X = c).
              LEMMA I: a model with an idempotent is trivial.  (runs9/vmrun/E23357_t1_idem.twee.out)
- h2_chain2.p law + a tau-chain of period 2 ((u*w)*u = u, (w*u)*w = w)  => a = b.  Unsatisfiable (first w = u, then Lemma I).
              With u = w: an element with (u*u)*u = u forces triviality.
- period 3 by hand: x_{n+3} = x_n gives p_n = x_{n-1}*x_n = x_{n+1}*x_{n-1}... precisely x_{n+1} = x_{n-2}, so
              (F5) x_{n+1}*x_{n-1} = x_n reads x_{n-2}*x_{n-1} = x_n, i.e. p_{n-1} = x_n; then p_n*x_{n-1} = x_{n+1} reads
              x_{n+1}*x_{n-1} = x_{n+1}, and (F5) says it is x_n: the chain is constant, an idempotent, trivial by Lemma I.
- g1_Lfix.p   law + (d*c = c for some c,d)  => a = b.  Unsatisfiable (runs9/vmrun/E23357_g1_Lfix.twee.out).
              LEMMA L: in a nontrivial model NO left translation has a fixed point:  x*y != y for all x,y.

## 5. The "power + shift automorphism" trick (hand-derived; makes "periodic point of unknown period" first-order)
If M is a finite model and F is a term-definable self-map of M^j (possibly with parameters), F has a periodic point of some
period k.  N := M^k is again a model, the cyclic coordinate shift f is an automorphism of N, and the tuple e of the orbit
satisfies F(e) = f(e) (parameters become f-fixed constant tuples).  So "law + automorphism f + F(e) = f(e) |- a = b"
PROVES that all finite models are trivial.  Files: f5_shift_chain.p (tau-chain: (e*f(e))*e = f(f(e))),
f7_shift_Lorbit.p (L_d-orbit: f(d) = d, d*c = f(c)), f6_shift_square.p (c*c = f(c)).  Period 1 of each is already proved
(Lemma I, Lemma L); period 2 and 3 of the tau-chain too.

## 6. Corollaries of Lemma L (hand-derived from the machine lemma; hold in every NONTRIVIAL model)
(L)  x*y != y.           (R') x*y != x: if c*v = c, write v = y*z; then A_y(c)*(c*(y*z)) = c reads A_y(c)*c = c, a fixed point of L. 
(T)  (y*x)*y is none of x, y, y*x:  = y is a fixed point of L_{y*x}; = y*x is a fixed point of R_y; = x gives x*(x*(y*z)) = x, a fixed point of R.
(C)  consecutive elements of a tau-chain are distinct; no tau-chain has period 1, 2 or 3.
So the multiplication table of a nontrivial model is "doubly deranged": no idempotents, x*y never equals a factor.

## 7. Structure of a minimal finite counterexample (hand-derived; uses Lemma I and a published theorem)
Let M be a nontrivial finite model of least size.  Every proper quotient and every proper submagma is a smaller model, hence
trivial; a one-element submagma is an idempotent, impossible by Lemma I.  So M is SIMPLE, has NO PROPER SUBALGEBRAS, and * is
onto.  Szendrei (J. Austral. Math. Soc. A 48 (1990) 434-454, "Simple surjective algebras having no proper subalgebras"):
such an algebra is quasiprimal, or affine, or term equivalent to a matrix power of a unary permutational algebra.
(c) matrix power of a unary algebra: (x*v)_i = g_i(one coordinate of x or of v), g_i permutations.  Chase coordinate i of
    ((y*x)*y)*(x*(y*z)) down the term: it must end at x, coordinate i.  If i takes the Left branch it needs L,L,R; if it takes
    the Right branch it needs R,L.  An index with side R forces its successor to have side L and to return to it, but an index
    with side L needs side L at its successor: contradiction either way.  No such model.
(b) affine: x*y = Ax + By + c over a ring acting on (M,+).  The law gives B^3 = 0, A^2 B + B A = 1, A^3 + A B + B^2 A = 0.
    Then over ANY ring (integer coefficients only, so every characteristic):  B A B^2 = B^2 (r2*B^2), A^3 B^2 = 0 (r3*B^2),
    (AB)^2 = AB (A*(r2*B)), V: A - ABA + AB^2 + B^2 A B = 0 (A*r2 - r3*B), AB*V gives AB^2 = 0, so r2*B gives BAB = B,
    B*V gives B^2 = 0, V gives A = ABA, r3 gives A^3 = -AB, r2*A gives A^2 + B A^2 = A, times A on the left: A^3 = 0,
    so AB = 0, A = ABA = 0, and r2 says 0 = 1.  No affine model in any characteristic (extends the lab's nclin result).
=> a least nontrivial finite model is QUASIPRIMAL with no proper subalgebras: Aut(M) acts without fixed points and every
   operation commuting with Aut(M) is a term operation (tame-congruence type 3).  No abelian/affine/unary structure to exploit:
   the finite problem is "generic", which is why linear and Dedekind-type attacks see nothing.

## 8. Infrastructure note (20:36 AKST): the VM root disk is 100% full (0 bytes free).  My jobs h4_chain4, f1_tau_idem,
f5_shift_chain died with truncated outputs (exit 1) for that reason, NOT because the provers gave up; two submissions
arrived as empty files.  I removed only my own already-copied outputs on the VM (about 2 MB) and resubmitted with E and
Vampire, whose outputs are small.  Other agents' Twee jobs will fail the same way until space is freed.

## 9. Correction to my own first versions of the shift theories
The versions with the shift only as an ENDOMORPHISM (f5b/f6b/f7b, started 20:38, stopped by me at 20:40) are worthless: for ANY
nontrivial model M, N = M^(natural numbers) with the one-sided shift and a forward orbit satisfies them, so they can be refuted
only if the law itself is trivial.  The content of finiteness is the BIJECTIVITY of the shift (orbits extend backwards for
ever), so f5/f6/f7 keep the inverse g.  They are refutable iff no model (finite or infinite) has a shift-homogeneous
bi-infinite orbit; in a "term-like" infinite model such orbits cannot exist (x -> d*x, x -> x*x, tau all increase size).
Running on Vampire (small outputs; the VM disk is full): E23357_f5_shift_chain_v, E23357_f7_shift_Lorbit_v, E23357_f6_shift_square_v.

## 10. More forbidden patterns (hand, from Lemma L; nontrivial models)
- d*(d*z) != d for all d,z (s*(d*(d*z)) = d with s = (d*d)*d, so equality would be a fixed point of L_s); more generally
  x*v != x always (R').  In a finite model: d is never a periodic point of L_d, and every L_d-periodic point w has s_d*w = d.
- R1_reduced_fmb.p: the law + (L), (R'), (T), no period-2 chain + two redundant consequences: a theory whose finite models
  are exactly the nontrivial finite models of the law, with strong pruning clauses for SAT / finite model building.

## 11. A NEGATIVE METHOD RESULT (hand-derived): periodic-orbit / idempotent-power axioms carry no finiteness content
Claim. Let F be a term-definable self-map (parameters allowed) of M^j.  The theories
   (a) law + automorphism f with inverse g + "F(e) = f(e)" (parameters f-fixed)        [my f5, f6, f7]
   (b) law + idempotent power: functions E, S with S o F = E = F o S, E o S = S          [my f1; the lab's tiers w1, w3]
have a model with two elements as soon as the law has ANY nontrivial model.  So they prove a = b only if the law alone does.
Proof. Let M be a nontrivial model and x_0, x_1 = F(x_0), ... a forward orbit.  In the ultrapower M* = M^N/U the classes
X_k = [x_{n+k}]_n (k in Z) form a BI-INFINITE orbit.  (a): N = (M*)^Z with the two-sided shift and e = (X_i)_i.
(b): let C be the union of all F-cycles of M* together with one bi-infinite orbit; F is a bijection of C; map every
connected component of the functional graph of F onto C equivariantly (inside a component that meets C: push forward into C
and pull back along the bijection; a component with no cycle has a height function h(F p) = h(p)+1, send p to the point
of the bi-infinite orbit of index h(p)).  That map is E, and S = (F|C)^{-1} o E.   []
Consequences: (i) I stopped my runs of f5/f6/f7 (they were tests of "the law is trivial" in disguise).
(ii) For every fixed k, "no tau-chain of period k" is a first-order statement (true for k = 1,2,3), but NO uniform
first-order argument can cover all k unless the law is trivial; a proof of the finite side by periodic chains would need a
genuine induction on k.  (iii) The only first-order finiteness principle with content is DEDEKIND: a definable map that the
law makes injective (resp. onto) is a bijection.  For that one needs term left/right inverses, and for this law no variable
except x can be recovered (y only through (y*x)*y, z never), which is why every Dedekind search came back empty.
(iv) What is NOT subject to this obstruction: global counting (section 3) and explicit model search.

## 12. Tight (square-extremal) models do not exist (hand-derived, uses Lemma L via R')
Always: x in ((y*x)*y)*M, so the fibre {x' : y*x' = y*x} of L_y is CONTAINED in the row image of A_y(x) = (y*x)*y.
(T1)  equality:  y*(A_y(x)*u) = y*x for all u.     [holds when the counting bound n <= r_y k_v is an equality for all y |> v:
      then k_x k_v <= n, with sum r <= sum k this forces r = k = sqrt(n), D(q) = M*q, and row images = fibres.]
THEOREM: law + (T1) => trivial.
Proof. Let a in T_z (a = A_y(z)), q = z*v with v in y*M, so a*q = z and A_a(q) = (a*q)*a = z*a.  (T1) for the pair (a,q):
a*((z*a)*u) = a*q = z for all u; u := z gives  a*A_z(a) = z.  So along any tau-chain (x_0 = z, x_1 = a, x_{n+1} = A_{x_{n-1}}(x_n)):
x_n*x_{n+1} = x_{n-1}, besides (F5) x_{n+1}*x_{n-1} = x_n.  Then x_3 = (x_1*x_2)*x_1 = x_0*x_1 and x_4 = (x_2*x_3)*x_2 = x_1*x_2 = x_0,
x_5 = x_1: the chain has period 4.  Now the law at (x,y,v) = (x_0, x_2, x_1)  [x_2 |> x_1 because x_2*x_0 = x_1]:
A_{x_2}(x_0) = (x_2*x_0)*x_2 = x_1*x_2 = x_0 and x_0*x_1 = x_3, so the law says x_0*x_3 = x_0: a fixed point of a right
translation, impossible in a nontrivial model (R').   []
So in every nontrivial model some row image of (y*x)*y is strictly larger than the fibre of L_y through x: the counting
bound n <= r_y k_v is strict somewhere, finite models (if any) are not of "net / affine-plane" type.
(Twee confirmation queued: x4_T1.p.)
- x4_T1.p  law + (T1)  => a = b.  Unsatisfiable (Twee; runs9/vmrun/E23357_x4_T1.twee.out): section 12 machine-confirmed.
  (Shorter reason: (T1) gives x_1*x_2 = x_0, but x_1*x_2 = (x_2*x_0)*x_2 = A_{x_2}(x_0), and (T) forbids A_y(x) = x.)

## 13. T_x always has at least two elements; a fixed-point-free self-map of T_x (hand-derived, nontrivial models)
For a in T_x put c = A_x(a) (so c*x = a by F4).  Then  theta_x(a) := a*c = (c*x)*c = A_c(x)  lies in T_x again, and
theta_x(a) != a by (R').  So |T_x| >= 2 for every x (sharpening Lemma S), T_x is closed under theta_x, and in the
free-model picture theta_x is injective and not onto: THE natural Dedekind candidate.  But its injectivity needs the left
factor of a product, for which there is no term; tau(u,w) = (w, A_u(w)) has the same defect.
- d1_Ainj_test.p (does the law prove y -> (y*w)*y injective?): Vampire 900 s, Timeout (no proof; expected, see section 11(iii)).

## 14. The infinite side: what the structure looks like (hand-derived, heuristic where said)
- Everything is ONE conditional rule: A_y(x)*(x*v) -> x whenever y |> v.  In a hypothetical free model D(v) = {left factor
  of v} + T_v, so the rule splits into the law and (F3); all further "critical pairs" (F4, F5, ...) are instances in which
  an inner product has itself collapsed.  The completion is infinite; chains x_{n+1} = (x_{n-1}*x_n)*x_{n-1} with
  x_{n+1}*x_{n-1} = x_n give an infinite family of collapses of growing size.
- Any nontrivial model has: no idempotent, x*y never a factor, |T_x| >= 2, not every right translation bijective,
  T_w != M for some w, row images of (y*x)*y strictly bigger than fibres somewhere, no linear/affine/projection structure,
  and M sits "thinly" inside (rows) x (columns).  A greedy construction must respect all of these.
- v1_deranged_refute.p restates "the law is trivial" as "law + (L) + (R') is inconsistent" (Vampire; result below).

## 15. Finite model search with the pruning lemmas
- R1_reduced_fmb.p (law + (L),(R'),(T) + redundant consequences), Vampire FMB, 1200 s: sizes 1..9 refuted in under 3 minutes
  (the lab's plain run needed far longer for the same sizes), size 10 not finished (runs9/vmrun/E23357_R1.vfmb.out).
  So: no nontrivial model of size <= 9 (reconfirmed); size 10 open.
- R3_fmb_aut5.p: heuristic search for models with a fixed-point-free automorphism of order 5 (sizes 10, 15); result below.
- R3_fmb_aut5.p (free automorphism of order 5), Vampire FMB 900 s: sizes below 10 refuted, size 10 NOT finished
  (runs9/vmrun/E23357_R3_aut5.vfmb.out).  No information about size 10.
- v1_deranged_refute.p (law + x*y != y + x*y != x inconsistent? i.e. is the law trivial), Vampire 900 s: Timeout, no refutation.
- g4_commute.p (does c*d = d*c force c = d?), Twee 600 s: Timeout, no proof.

## 16. What I would do next
1. Finite side: only two routes are open (section 11): (i) COUNTING: sharpen section 3 using the new facts (x*y is never a
   factor, |T_x| >= 2, row images of (y*x)*y strictly contain fibres somewhere, theta_x fixed-point-free on T_x);
   (ii) SEARCH: a dedicated SAT encoding of R1_reduced_fmb.p for n = 10..16 with symmetry breaking (Vampire's FMB stalls at
   n = 10), then structured families that are NOT regular group actions (the lab's tisat covered regular ones to 40):
   semiregular automorphism groups with 2-4 orbits.
2. A genuine induction on the period of tau-chains (period 4 is the first open case, h4_chain4.p) is the only way the
   chain idea can still give the finite side; there is no uniform first-order shortcut.
3. Infinite side: a greedy construction has to carry the whole chain structure (F5) as invariant; the conditional-rule
   description of section 14 (D(v) = {left factor} + T_v) is the place to start.  Equivalent formulation of "the law is
   trivial": law + (x*y != y) + (x*y != x) is inconsistent (v1_deranged_refute.p), which gives provers a negative literal to
   resolve against.

## 17. Last results (21:38 AKST)
- h4_chain4.p (tau-chain of period 4 => trivial?), Twee 600 s on a healthy disk: TIMEOUT, no proof
  (runs9/vmrun/E23357_h4t.twee.out).  Period 4 is the first period that does not collapse quickly (1, 2, 3 do, by (L), (R')).
  CONJECTURE (C): for every k, a nontrivial model has no tau-chain of period k (equivalently for the finite side: it is
  enough to prove this, or the analogous statement "no left translation has a periodic point", for all k).  k = 4 open.
- Still QUEUED on the VM when I stopped (the VM was saturated): E23357_p2 (Twee, p2_L2cycle.p: a left translation with a
  2-cycle => trivial?) and E23357_R4_aut3 (vfmb, R4_fmb_aut3.p: models with a free automorphism of order 3, size 12).
  Collect with:  python -m p9.vmrun collect --prefix E23357

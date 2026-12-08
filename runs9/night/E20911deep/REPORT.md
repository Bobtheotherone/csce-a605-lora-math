# E20911deep — report (agent E20911deep, night 2026-12-01)

Target: finite models of E20911 `x = (y*y)*(((z*x)*x)*z)` (dual E25087).
Notation: loop product written `xy` or `x∘y`; ρ = right inverse (xρ(x)=e), λ = left inverse (λ(x)x=e), s(u)=uu,
R_u(z)=zu, L_z(u)=zu.

## 1. Reduction re-derived by hand (status: hand-derived, checked line by line; NO error found)
Finite model M of E20911, h_z(x)=((z*x)*x)*z.
1. Law = `L_{y*y}(h_z(x)) = x`. Finite ⇒ h_z injective ⇒ bijective, and L_{yy}=h_z^{-1} for all y,z. So h_z=h and
   L_{yy}=L:=h^{-1} do not depend on z, y.
2. z:=x: h(x)=((x*x)*x)*x = L(x)*x.
3. z:=a=y*y: h(x)=((a*x)*x)*a=(L(x)*x)*a=h(x)*a, h onto ⇒ m*a=m for all m. Two squares a,b: a=a*a=L(a)=b*a=b
   (a*a=a since a is a right identity; L_a=L_b=L; b*a=b). So y*y=e constant, m*e=m, L=L_e.
4. h(x)=R_z(...) and h onto ⇒ R_z onto ⇒ bijective.
5. With x=L(c): (z*x)*x = c/z, and z ↦ (z*x)*x = R_x^2(z) is a bijection; so for every w,c there is z with w*z=c:
   L_w onto ⇒ bijective. M is a quasigroup.
6. x∘y := x*(e\y): loop with identity e (e*e=e); ρ(x)=e*x=L_e(x); x*y=x∘ρ(y). Law ⇔ ρ(((z∘ρx)∘ρx)∘ρz)=x ⇔
   (★) ((z∘u)∘u)∘ρ(z) = λ(λ(u)).  z=e gives u∘u=λ²(u).  Converse: a loop with (★), x*y:=x∘ρ(y), is a model of E20911
   (uses only ρλ=id, true in every loop).
7. E33273 in M reads (y*h(x))*y=x ⇔ (y∘x)∘ρ(y)=x (CIP). Given ★, CIP ⇔ right alternative (R_u²=R_{uu}); CIP ⇒ ρ automorphism
   (classical for CI loops) and then left alternative; so CIP+★ gives all black-box hypotheses (B=ρ, θ=λ²).
   NOTE: "finite ★-loops have CIP" is therefore EQUIVALENT to "finite E20911 models are trivial" (no shortcut).

CAUTION found while re-deriving: ★ is the conjunction of (★0) ((zu)u)ρ(z)=uu and (SQ) uu=λ²(u). ★0 alone is weaker
(z=e is vacuous in ★0). Do not drop SQ.

## 2. Structural reformulations (hand-derived)
(a) Right-translation form. R={R_u} is a sharply transitive set of permutations containing id. Since R_{ρz}=the member r of R
    with r(z)=e:   ★0 ⇔ for all g,h in R: (h g² h⁻¹)(e) = g²(e)  ⇔ g⁻²hg²h⁻¹ fixes e.
    CIP ⇔ the same with g in place of g².
(b) D_c(z):=c/ρ(z). In ANY loop, z⊙'c := c/ρ(z) is again a loop M' ("derived loop", same e, same ρ, λ);
    M'''≅M via ρ (M''' is x,y ↦ λ(ρx∘ρy)); CIP ⇔ M'=M.  ★ ⇔ D_{s(u)}=R_u².
(c) P:=M' has left translations L^P_z = R_{ρz}^{-1} and right translations R^P_c = R_{σc}² (σ=ρ²=s^{-1}).
    Hence P satisfies (★★)  (z·(z·x))·λ(z) = x   i.e.  R^P_{λz} = (L^P_z)^{-2},
    and conversely: finite ★-loops M  <->  finite loops P with ★★ (M: x∘y = λ(y)\_P x).  M has CIP ⇔ P has CIP ⇔ P left
    alternative ⇔ P=M.
(d) Division is term-definable: c/w=(λ(w)σ(c))σ(c),  (z/u)/u=λ(z\(uu)),  z\c=ρ((z/σc)/σc).
(e) Small identities: (vv)ρ(v)=v, λ³(u)u=λ(u), ((uu)u)ρ(u)=uu; λ has no fixed point and no 2-cycle on M\{e}.

## 3. E20911 finite models as "left division in a ★★-loop" (hand-derived)
Combining 1 and 2(c): finite E20911 magmas are exactly (P, x*y := y\x) for a finite loop (P,·) with
  (★★)  z·λ(x) = x\(x\z)   (λ = left inverse),
because x*y = x∘ρ(y) = (L^P_y)^{-1}(x).  [Check: y*y=e, e*w=ρ(w), law ⇔ ((z*x)*x)*z=λ(x) ⇔ z\(x\(x\z))... i.e. L_x^{-2}z = z·λ(x).]

## 4. A whole family excluded by hand: right translations affine over an abelian group
Suppose RMlt(M) ≤ Hol(N) with N an abelian group acting regularly (i.e. z∘u = u + φ_u(z), φ_u ∈ Aut N). Then
P is z·x = z + χ_z(x) and ★★ at fixed b reads (χ_z − 1)(λb) = (χ_b^{-2} − 1)(z): the map β(z,w)=(χ_z−1)(w) is BIADDITIVE.
So P is the circle loop z·x = z+x+zx of a finite nonassociative ring (N,+,zx:=β(z,x)), i.e. P = 1+N inside the unital hull,
and ★★ ⇔ for all b in 1+N:  Lm_b invertible, λ(b)=Lm_b^{-2}(1), λ(b)b=1, and Rm_{λ(b)} = Lm_b^{-2}.
Consequences (all hand-derived):
 * N cyclic ⇒ product commutative ⇒ P commutative ⇒ λ=ρ ⇒ λ²=id ⇒ uu=u ⇒ trivial.  (commutative ★/★★ loops are trivial.)
 * N = N² (the quotient N/N² is an abelian-group ★★-loop, hence trivial); so N is never nilpotent; left annihilator = 0.
 * Polynomial ("first order") obstruction. Let the product be F_q-bilinear, d = dim_{F_q} N, n in N, b=1+tn (t in F_q),
   L=Lm_n on N, W=adj(1+tL) (deg <= d-1), delta=det(1+tL) (deg <= d, no zero on F_q).  Then
   lam(b) = 1 - t[W delta + W^2]n/delta^2, and the two conditions "Rm_{lam b} = Lm_b^{-2}" and "lam(b) b = 1" become
     (P1) delta^2 m - t m.([W delta + W^2] n) - W^2 m = 0   (all m in N),
     (P2) delta^2 t n - t [W delta + W^2] n - t^2 ([W delta + W^2] n) n = 0,
   polynomial in t, each of the form t*g(t) with deg g <= 2d-1 resp. 2d, vanishing at the q-1 nonzero t.
   (P1): if q-1 >= 2d then g=0; g(0) = 2(nm - mn). So q odd, q >= 2d+1 => N commutative => P commutative => trivial.
   (P2): if q-1 >= 2d+1 then g=0; g(0) = n - 2n = -n. So q >= 2d+2 (any characteristic) => N = 0.
   (This is the finite shadow of the fact that a formal/analytic loop cannot satisfy starstar: to first order the left inverse
   of 1+tn is 1-tn, but starstar forces 1-2tn.)
   Hence NO model with RMlt(M) inside the holomorph of Z_p^d when p >= 2d+1 (p odd), e.g. orders 25, 49, 343, 11^k (k<=5).
   Not covered: 2^d (d >= 4; d <= 3 excluded by the FMB bound "no model of size <= 10"), 3^d (d >= 3), 5^d (d >= 3), 7^d (d >= 4)...
   A non-elementary abelian N has the model N/pN as quotient, so only elementary abelian N need be searched.
 * Meaning for a minimal counterexample: it is a SIMPLE loop (the varieties of star / starstar loops are closed under
   quotients), so Mlt(P)=LMlt(P)=RMlt(M) is a PRIMITIVE permutation group; if it is of affine type (O'Nan-Scott), P is in
   this family. So a minimal counterexample of order p^d with primitive affine multiplication group needs p <= 2d.

## 5. Machine status (20:20-20:30)
* The 12 jobs started at 20:00 (★ ⊢ CIP / RA / LA / ρ automorphism / triviality; quasigroup form ⊢ E33273), Twee and
  Vampire, 900 s: ALL TIMED OUT (no proof). Twee's rule list for loop_H shows no collapse (runs9/vmrun/e20911_loop_H.twee.out).
* Remark on earlier model searches: the families "a*b = a f(a^-1 b)" and "phi(a) psi(b)" on groups and "linear" are
  VACUOUS for E20911 (hand argument): in a finite model x*x is constant, which fails for a*b=a f(a^-1 b) unless trivial;
  and a quasigroup isotopic to a group gives a loop M that is a group, where ★ forces triviality. So apart from the generic
  FMB bound (no model of size <= 10) no real model search had been done. Two new structured families are searched here:
  (i) circle loops of nonassociative rings on Z_2^4 and Z_3^3 (gen_ring.py), (ii) loops on {e} u Z_m with the shift as
  automorphism (gen_cyc.py).

## 6. Loops with an automorphism group regular on the non-identity elements (hand-derived exclusion, abelian case)
Let P be a finite ★★-loop and A ≤ Aut(P) act regularly on P\{e}; identify P = A ∪ {∞} (∞ = e), α_g(x)=gx.
Put f := L_1 (f(w)=1·w, f(∞)=1), a := f^{-1}(∞) = ρ(1), l := λ(1) = a^{-1}; λ(g)=gl; x·y = x f(x^{-1}y).
★★ at z=1 is R_l = f^{-2}, i.e.  (Φ)  f^{-2}(y) = y·f(y^{-1} l)  for y in A.  Consequences: f(l)=a, f(1)=l² (=λ²(1)).
SUMMATION ARGUMENT. Map to the abelianisation Ā=A/A' (additive), S := Σ_{y in A} ȳ = |A'|·σ with σ = Σ_{Ā} (0 or the unique
involution of Ā). Sum (Φ) over y ≠ f(1) (the only y where both sides are ∞):
  LHS: f^{-2} maps A\{f(1)} onto A\{f^{-2}(∞)} = A\{l}: sum = S − l̄ = S + ā.
  RHS: Σ ȳ = S − 2 l̄ = S + 2ā;  w=y^{-1}l runs over A\{a}, f maps it onto A\{1}: sum = S.   So S + ā = 2S + 2ā, i.e. ā = −S.
(The same relation already follows from "R_1 is a bijection".)
 * A abelian: a = −S is 0 or the unique involution t.  a=1_A gives 1·1 = e, impossible (b·b=λ²(b)≠e);  a=t gives l=t, f(1)=l²=1,
   i.e. 1·1=1, impossible.  HENCE: no finite ★★-loop (no finite E20911 model) has an abelian group of automorphisms acting
   regularly on the non-identity elements; in particular none has an automorphism permuting P\{e} in one cycle.
   (Cross-check by a different route for the cyclic case: <α,f> would be a 2-transitive group with an (n−1)-cycle; by Jones's
   classification it is A_n, S_n, affine with a Singer cycle, PSL_2(p)≤G≤PGL_2(p), M_11, M_12 or M_24; the Möbius case and the
   Singer case are excluded by direct computation; the summation argument kills all of them.)
 * A nonabelian: the necessary conditions are  ā = −S in Ā,  ord(a) ≥ 4 (λ = right multiplication by a^{-1} has no cycle of
   length ≤ 3).  This kills S_3, D_n (n odd), D_4, Q_8, A_4, D_6, S_4, F_20, Z_3×S_3, but NOT: Dic_3 (|P|=13, excluded by sec. 7),
   D_8, SD_16, Q_16 (17), D_10, Dic_5 (21), Z_7:Z_3 (22), SL_2(3), Dic_6, D_12, Z_3:Z_8 (25), Dic_7 (29).
   (gen_reg_sat.py --prune prints the number of admissible l per group: 2 for each group of order 16.)

## 7. Machine result: no nontrivial finite ★-loop of order <= 13  (improves "no E20911 model of size <= 10")
File runs9/night/E20911deep/fmb_loop.p (loop axioms with cancellation, ρ, λ, ★, a≠e; every finite ★-loop with >= 2 elements
is a model of its own size), Vampire 5.1.2 FMB, 1200 s: output runs9/vmrun/E20911deep_fmb_loop.vfmb.out shows
"TRYING [1] ... TRYING [13], TRYING [14]" then time limit: sizes 2..13 are refuted, size 14 unfinished.
By section 1 (finite E20911 models = finite ★-loops, same carrier) E20911 and E25087 have no nontrivial model of size <= 13.

## 8. SAT-style searches on the VM (propositional TPTP files solved by Vampire's FMB/SAT core)   [status at 21:10]
Trick: a propositional cnf file (0-ary predicates) is solved directly by `vfmb` (CaDiCaL); so any finite search can be run
on the VM without local compute. Generators (light Python, in this folder): gen_ring2_sat.py, gen_ringp_sat.py (ring family
of sec. 4, structure constants unknown), gen_reg_sat.py (sec. 6, A regular), gen_semireg_sat.py (automorphism of prime order q,
k orbits; this covers EVERY loop with a nontrivial automorphism whose prime-order automorphisms are fixed-point-free on
P\{e}, in particular every minimal counterexample with Aut != 1).
Results so far (each line: file -> vmrun output):
 * ring2sat_4.p -> runs9/vmrun/E20911deep_r2sat4.vfmb.out : Unsatisfiable. No F_2-algebra on F_2^4 gives a ★★ circle loop
   (so: no model of order 16 with RMlt(M) in the holomorph of Z_2^4; with sec. 4, none on any abelian group of order 16).
 * cyc_11.p (first-order FMB, shift automorphism on {e} u Z_11) -> E20911deep_cyc11.vfmb.out : Unsatisfiable (agrees with sec. 6).
 * first attempt ring_2_4.p (first-order encoding) ran out of memory in grounding; superseded by the propositional encoding.
 * ring2sat_3.p -> E20911deep_r2sat3.vfmb.out : Unsatisfiable (order 8; consistent with sec. 7).
 * POSITIVE CONTROLS: sanity_all_positive.p (conjunction of four control instances, one per generator, in which ★★ is replaced
   by the group law R_{lam(b)} = L_b^{-1}: a nonzero nilpotent commutative ring on F_2^2 and on F_3^2, Z_7 = {inf} u F_7^* with
   A = Z_6, and Z_7 with the automorphism of order 3) -> E20911deep_sanpos.vfmb.out : Satisfiable, as it must be.
 * fmb_loop_ge14.p (generic first-order FMB forced to size >= 14) -> E20911deep_fmb_ge14.vfmb.out : time limit at size 14
   (1200 s). Generic bound stays "no model of order <= 13".
 * P-form of the conjecture (★★ ⊢ CIP, ★★ ⊢ left alternative): P_cip.p (Twee, died at the memory limit after ~10^4 rules, no
   proof), P_la.p (Vampire 1200 s, timeout).
 * ring2sat_5.p (F_2^5, order 32) -> E20911deep_r2sat5.vfmb.out : time limit (1200 s), UNDECIDED.
 * regsat_13to22.p (A regular, 8 groups merged, no pruning) -> E20911deep_regsat1322.vfmb.out : time limit, UNDECIDED;
   replaced by the pruned instances regsat17p.p (D_8, SD_16, Q_16 with the necessary conditions of sec. 6 as unit clauses),
   regsat19to22p.p, regsat25to29p.p.
 * ringpsat_3_3.p (F_3-algebras on F_3^3, one-hot encoding, generator gen_ringp_sat.py) -> E20911deep_rp33.vfmb.out :
   Unsatisfiable. With sec. 4 (cyclic N excluded; N/pN is a smaller model): no model of order 27 with RMlt(M) inside the
   holomorph of an abelian group; same for order 16 (r2sat4). So the affine-type family is now excluded for all orders
   p^d except: 2^d (d >= 5), 3^d (d >= 4), 5^d (d >= 3), 7^d (d >= 4), 11^d (d >= 6), ...
 * semireg_15_16.p (orders 15 and 16 with an automorphism of prime order) -> E20911deep_semireg1516.vfmb.out : time limit, UNDECIDED.
 * regsat17p.p, regsat19to22p.p -> time limit, UNDECIDED.  CALIBRATION: regsat13p_Dic3.p (order 13, where sec. 7 already
   proves there is no model) also hits the 500 s limit: the f-only propositional encoding of sec. 6 is hard for CDCL
   (the refutations are counting arguments, like the summation argument), so these time-outs carry no evidence either way.
   The first-order encoding with the whole loop table (reg_<A>.p, as cyc_11.p which was refuted in seconds) is tried last
   for D_8, SD_16, Q_16 (tags E20911deep_regfo_*).
 * FIRST-ORDER encoding works: reg_D8.p, reg_SD16.p, reg_Q16.p (loop table on {e} u A, A acting by left multiplication as
   automorphisms, ★★ at the base point) -> runs9/vmrun/E20911deep_regfo_D8.vfmb.out, ..._SD16..., ..._Q16... :
   all three Unsatisfiable (Vampire FMB detects min = max model size 17 and refutes).
   With sec. 6 (abelian A and all other groups of order 16 excluded by hand):
   NO finite ★★-loop of order 17 has a group of automorphisms acting regularly on the non-identity elements.
 * reg_Dic5.p, reg_D10.p (order 21), reg_F21.p (order 22) -> E20911deep_regfo_Dic5 / _D10 / _F21 .vfmb.out : Unsatisfiable.
 * POSITIVE CONTROL for the first-order encoding: reg_Q8_assoc_sanity.p (associativity instead of ★★; Z_3^2 with Q_8 regular on
   the nonzero vectors) -> E20911deep_ctl_Q8.vfmb.out : Satisfiable (model found), as it must be.
 * reduced_theory_check.p (Twee) -> E20911deep_redchk.twee.out : Unsatisfiable, i.e. the reduced theory
   (loop P + ★★ + x*y := y\x) PROVES the law E20911.

## 9. Theorem assembled from sec. 6-8 (hand + machine)
No finite ★★-loop (equivalently: no finite E20911 model) of order n <= 24 has a group A of automorphisms acting regularly on
the non-identity elements.  Proof by order of A = n-1:
  n <= 13: no model at all (sec. 7).  |A| prime (n = 14, 18, 20, 24) or |A| = 15: A abelian, sec. 6.
  |A| = 14, 22: abelian or D_7, D_11 (l would be a reflection).  |A| = 18: abelian, D_9, Z_3xS_3, Z_3^2:Z_2 (no admissible l).
  |A| = 16: abelian; the six groups with |A'| = 2 (l would lie in A', order <= 2); D_8, SD_16, Q_16 by machine.
  |A| = 20: abelian; F_20 (l would be an involution); D_10, Dic_5 by machine.   |A| = 21: abelian; Z_7:Z_3 by machine.

## 10. Automorphisms of prime order (first-order FMB, generator gen_semireg_fo.py)
An automorphism of prime order q of a MINIMAL counterexample is fixed-point-free off e (its fixed points form a subloop), so it
has k=(n-1)/q orbits of length q.  Results:
 * semiregfo_15_q7.p (n=15, q=7, k=2) -> E20911deep_srfo15q7.vfmb.out : Unsatisfiable.
 * semiregfo_16_q5.p (n=16, q=5, k=3) -> E20911deep_srfo16q5.vfmb.out : Unsatisfiable.
 * semiregfo_15.p (q=2 or 7 merged), semiregfo_16.p (q=3 or 5 merged): time limit 700 s -> the cases (n,q) = (15,2), (16,3) are
   UNDECIDED.  semiregfo_23_q11.p (n=23, q=11): time limit 300 s, UNDECIDED.
 * n=14: n-1=13 is prime, so a nontrivial automorphism would be a 13-cycle off e: excluded by sec. 6.
Consequence: a minimal counterexample of order 14 has trivial automorphism group; of order 15 its automorphism group is a
2-group; of order 16 a 3-group (orders 15 = 2*7, 16-1 = 3*5).

## 11. Summary / what remains
PROVED (hand): reduction E20911-finite <-> ★-loops <-> ★★-loops (x*y = y\x); CIP <=> right alternative <=> P=M <=> triviality;
  exclusion of the affine family for p >= 2d+1; exclusion of abelian regular automorphism groups (summation argument).
PROVED (machine): no model of order <= 13; none in the affine family of order 16 or 27; none with a regular automorphism
  group for order <= 24 (with the hand part); the (n,q) cases above; reduced theory implies the law.
NOT PROVED: ★ ⊢ CIP (Twee/Vampire time out in both the M-form and the P-form; no saturation either, so equational
  independence is also open).  The finite side of E20911 is NOT settled.
My assessment: ★★ is a 2-variable loop identity (z(zx))λ(z)=x; as a group relation on P×P it only says V = K U^{-2} K^{-1}
  (U(z,x)=(z,zx), V(z,c)=(zc,c), K(z,x)=(x,λz)); the braid-type relation (JU)^3=C of the E13102 proof is exactly CIP and is
  missing. I see no reason why ★ should force CIP equationally, and no finiteness mechanism that would; a finite non-CIP
  model of order >= 14 remains possible. Every "abelian invariant" argument I found (summation over a regular automorphism
  group, first-order/polynomial obstruction for affine multiplication groups, parity of translations) kills only symmetric
  families.
NEXT: (1) dedicated SAT search for ★★-loops of order 14-18 with symmetry breaking on the forced chain
  λ(b) -> ρ(b) -> e -> b -> λ²(b) of L_b (five distinct elements) and with q=2, q=3 automorphisms; (2) affine family on
  F_2^5, F_2^6, F_3^4 with a better encoding (ring2sat_5.p timed out); (3) two-generator Twee runs with CIP instances restricted
  to the λ-orbit (e.g. goal λ(u)·(u·u) vs (λ(u)u)u ... ) to find the first identity that fails in the free ★-loop;
  (4) ask whether an infinite ★-loop without CIP exists (greedy construction on partial ★★-loops).
